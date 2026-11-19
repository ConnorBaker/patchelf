#!/usr/bin/env python3
"""Replay file-view counter-controls; never execute the inspected ELF objects."""
import argparse,hashlib,json,os,pathlib,subprocess,sys
p=argparse.ArgumentParser(description=__doc__)
for n in ['bundle','build','lake','mathlib','strip','out']:p.add_argument('--'+n,required=True,type=pathlib.Path)
a=p.parse_args();here=pathlib.Path(__file__).resolve().parent
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
m=json.loads((a.bundle/'manifest.json').read_text());r=json.loads((a.build/'result.json').read_text());assert r['status']=='pass'
for n,v in m['modules'].items():
 assert sha(a.bundle/v['file'])==v['sha256']==r['sources'][n]['source_sha256'],n
 assert sha(a.build/'olean'/(n+'.olean'))==r['sources'][n]['artifact_sha256'],n
for n in ['InsertionContext','PathWindowEdit','NameOnlyRuntimeCore']:
 assert m['modules'][n]['sha256']==json.loads((here/'source-pins.json').read_text())[n],n
subprocess.run([sys.executable,str(here/'make-controls.py'),'--input',str(a.bundle/'original-no-spare.elf'),'--strip',str(a.strip.resolve()),'--out',str(a.out.resolve())],check=True)
env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','TMPDIR','TMP','TEMP','LANG','LC_ALL','ELAN_HOME'}}
cmd=[str(a.lake.resolve()),'env','lean'];assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=a.mathlib,env=env,text=True).strip()==m['mathlib_commit']
v=subprocess.check_output(cmd+['--version'],cwd=a.mathlib,env=env,text=True);assert m['lean_commit']in v and m['lean_version']in v
env['LEAN_PATH']=str((a.build/'olean').resolve());cases=['original.elf','stripped.elf','no-section-header.elf']
x=subprocess.run(cmd+['-DmaxHeartbeats=200000','--run',str(here/'StrippedControl.lean')]+[str((a.out/f).resolve())for f in cases],cwd=a.mathlib,env=env,capture_output=True,text=True)
(a.out/'lean.stdout').write_text(x.stdout);(a.out/'lean.stderr').write_text(x.stderr);assert x.returncode==0 and not x.stderr
lines=x.stdout.splitlines();assert len(lines)==3
for line in lines:assert '\truntime=ok:root=130528;live=25;pltgot=131048/65512/0\t'in line,line
assert 'qualifiedSites=ok:66872/65472/66032'in lines[0]
assert 'watch=ok:130944/64;qualifiedSites=error:unique SYMTAB missing'in lines[1]
assert 'Boundary:error:requires bounded ordinary named section table; extended numbering unsupported'in lines[2]
(a.out/'report.json').write_text(json.dumps({'status':'pass','exit':x.returncode,'stdout':x.stdout,'input_manifest_sha256':sha(a.bundle/'manifest.json'),'build_result_sha256':sha(a.build/'result.json'),'scope':'Actual shared runtime file reads and old source-elected observers. No loader execution or writer refinement.'},indent=2)+'\n')
print(a.out/'report.json')
