#!/usr/bin/env python3
"""Replay actual certified insertion with history-aware exact undo on four cases."""
import argparse,hashlib,json,os,pathlib,subprocess,tempfile
p=argparse.ArgumentParser(description=__doc__)
for n in ['bundle','build','lake','mathlib','input']:p.add_argument('--'+n,required=True,type=pathlib.Path)
p.add_argument('--out',type=pathlib.Path);a=p.parse_args()
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
b=a.bundle.resolve();d=a.build.resolve();m=json.loads((b/'manifest.json').read_text());r=json.loads((d/'result.json').read_text())
assert r['status']=='pass'
for n,v in m['modules'].items():
 assert sha(b/v['file'])==v['sha256']==r['sources'][n]['source_sha256'],n
 assert sha(d/'olean'/(n+'.olean'))==r['sources'][n]['artifact_sha256'],n
assert sha(a.input)=='a471922cf522134cbaa8d9d9140889bf4194e93cf02df5d65d99e1145fbb3635','wrong original input'
env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','TMPDIR','TMP','TEMP','LANG','LC_ALL','ELAN_HOME'}}
cmd=[str(a.lake.resolve()),'env','lean'];cwd=a.mathlib.resolve()
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=cwd,env=env,text=True).strip()==m['mathlib_commit']
version=subprocess.check_output(cmd+['--version'],cwd=cwd,env=env,text=True)
assert m['lean_commit'] in version and m['lean_version'] in version
out=a.out.resolve() if a.out else pathlib.Path(tempfile.mkdtemp(prefix='history-undo-replay-'))
if a.out:out.mkdir(parents=True,exist_ok=False)
cases=[('runpath-nonempty','runpath','xxxxxxxx','e59f6384db71a7c26102e274717a01dbae947fb0f36c9cc1dc2312301bcb3653'),('runpath-empty','runpath','','c7b1b35fde2d4722d619512d8d41de454864d6badb3bb5ee980f4731c8528eb4'),('rpath-nonempty','rpath','xxxxxxxx','40d8150b9eea045e79985dbec8bbd8eef1cb63f88b2e7b3827257c0e166b8e86'),('rpath-empty','rpath','','6e6ea7e08ea8cf7a3eaa3fab4cbf7a41520c7b4a9349a67c498e09f0fcb3c51f')]
tsv=out/'cases.tsv';tsv.write_text(''.join('\t'.join([n,str(a.input.resolve()),mode,text,str(out/(n+'.elf'))])+'\n' for n,mode,text,_ in cases))
module='HistoryUndoMain';driver=b/m['modules'][module]['file'];env['LEAN_PATH']=str(d/'olean')
command=cmd+['-DmaxHeartbeats=200000','--run',str(driver),str(tsv)]
x=subprocess.run(command,cwd=cwd,env=env,text=True,capture_output=True)
(out/'stdout.txt').write_text(x.stdout);(out/'stderr.txt').write_text(x.stderr)
report={'status':'failed','manifest_sha256':sha(b/'manifest.json'),'build_result_sha256':sha(d/'result.json'),'driver_sha256':sha(driver),'input_sha256':sha(a.input),'command':command,'exit':x.returncode,'stdout':x.stdout,'stderr':x.stderr,'cases':[],'scope':'Actual source qualifier and public editWithUndo: insertion calls actual realize; inverse returns saved original and carries full reverse Effect at original watch. This is not standalone None.'}
try:
 assert x.returncode==0 and not x.stderr,(x.returncode,x.stderr)
 lines=x.stdout.splitlines();assert len(lines)==len(cases),x.stdout
 for (name,mode,text,expected),line in zip(cases,lines):
  assert line.startswith(name+'\tliteralUseful=certified;publicHistory=ok;watch=') and line.endswith(';sameSize=true;exactUndo=true;bothEffects=certified'),line
  target=out/(name+'.elf');actual=sha(target);assert actual==expected,(name,actual,expected)
  undo=out/(name+'.elf.undo');assert undo.read_bytes()==a.input.read_bytes(),'undo is not exact original'
  report['cases'].append({'label':name,'mode':mode,'request_utf8_hex':text.encode().hex(),'target_sha256':actual,'literal_source_record':'certified','actual_public_history':'ok','undo_sha256':sha(undo),'both_full_effects':'certified_at_same_source_watch'})
 assert sha(a.input)==report['input_sha256'],'input modified'
 report['status']='pass'
finally:(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
print(out/'report.json')
