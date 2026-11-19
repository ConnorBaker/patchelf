#!/usr/bin/env python3
"""Replay actual Lean readers/writers; never execute input/output ELF files."""
import argparse, hashlib, json, os, pathlib, signal, struct, subprocess, tempfile, time
ap=argparse.ArgumentParser()
ap.add_argument('--lake',required=True); ap.add_argument('--mathlib',required=True)
ap.add_argument('--imports',required=True,help='Verified consistent parent plus six compiled source modules')
ap.add_argument('--low-cli',required=True,help='Pinned RuntimeNewText NewTextMain.lean')
ap.add_argument('--source',required=True); ap.add_argument('--out',required=True)
a=ap.parse_args(); root=pathlib.Path(__file__).resolve().parent
out=pathlib.Path(a.out);out.mkdir(parents=True,exist_ok=False)
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
source=pathlib.Path(a.source).resolve()
assert sha(source)=='83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01','Different fixture'
env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','TMPDIR','TMP','TEMP','LANG','LC_ALL','ELAN_HOME'}}
env['LEAN_PATH']=str(pathlib.Path(a.imports).resolve())
report={'status':'running','source_sha256':sha(source),'cases':[]}
def run(label,module,args,expected=0):
 cmd=[a.lake,'env','lean','-DmaxHeartbeats=200000','--run',str(module),*map(str,args)]
 start=time.monotonic()
 with (out/(label+'.stdout')).open('w') as o,(out/(label+'.stderr')).open('w') as e:
  p=subprocess.Popen(cmd,cwd=a.mathlib,env=env,stdout=o,stderr=e,start_new_session=True)
  try: code=p.wait(timeout=90)
  except subprocess.TimeoutExpired:
   os.killpg(p.pid,signal.SIGKILL);p.wait();raise
 stdout=(out/(label+'.stdout')).read_text();stderr=(out/(label+'.stderr')).read_text()
 report['cases'].append(dict(label=label,command=cmd,exit=code,seconds=time.monotonic()-start,stdout=stdout,stderr=stderr))
 (out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
 assert (code==0 if expected==0 else code!=0),(label,code,stderr)
 return stdout,stderr
alias=out/'nonzero-empty-name.elf';data=bytearray(source.read_bytes())
assert struct.unpack_from('<I',data,768)[0]==56
assert data[2016+1691]==0
struct.pack_into('<I',data,768,1691);alias.write_bytes(data)
normal=out/'ordinary.elf';weak=out/'ordinary-low.elf';bad=out/'alias-low.elf';refused=out/'alias-refused.elf'
run('ordinary-strong',root/'sources/RetainedNewTextMain.lean',[source,normal,'$ORIGIN/lib'])
run('ordinary-low',a.low_cli,[source,weak,'$ORIGIN/lib']);assert sha(normal)==sha(weak)
run('alias-low',a.low_cli,[alias,bad,'$ORIGIN/lib'])
_,err=run('alias-strong',root/'sources/RetainedNewTextMain.lean',[alias,refused,'$ORIGIN/lib'],1)
assert 'retained elected name aliases new write' in err and not refused.exists()
good,_=run('ordinary-readers',root/'sources/AptRetainedReaders.lean',[source,normal])
changed,_=run('alias-readers',root/'sources/AptRetainedReaders.lean',[alias,bad],1)
assert 'changedSelectedSymbolNames=0' in good and 'sufficientAllGNUQueryEqualityCertificate=true' in good
assert 'changedSelectedSymbolNames=1' in changed and 'sufficientAllGNUQueryEqualityCertificate=false' in changed
report.update(status='pass',target_sha256=sha(normal),alias_sha256=sha(alias),scope='Finite actual readers; alias certificate failure does not prove GNU lookup inequality.')
(out/'report.json').write_text(json.dumps(report,indent=2)+'\n');print(out/'report.json')
