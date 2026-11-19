#!/usr/bin/env python3
"""Replay eleven source-admission/meaning/inverse controls; do not execute ELF."""
import argparse,gzip,hashlib,json,os,pathlib,subprocess,sys
p=argparse.ArgumentParser(description=__doc__)
for n in ['imports','repo','lake','mathlib','provider','no-path','out']:p.add_argument('--'+n,required=True,type=pathlib.Path)
a=p.parse_args();here=pathlib.Path(__file__).resolve().parent;sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
with gzip.open(here/'artifact-pins.json.gz','rt')as f:pins=json.load(f)
for n,h in pins.items():
 if n!='ReviewRemovalMain':assert sha(a.imports/(n+'.olean'))==h,n
meta=json.loads((here/'verified-final-records.json').read_text())['new_sources'];tool=json.loads((here/'toolchain.json').read_text())
rel=pathlib.Path('research/dynamic-path-window/insertion/placement/comparison')
drivers={'ReviewRemovalMain':here/'ReviewRemovalMain.lean','JointRemovalMain':a.repo/rel/'runtime-got/sources/JointRemovalMain.lean','ReactivateMain':a.repo/rel/'trailing-reactivation/sources/ReactivateMain.lean'}
for n,f in drivers.items():assert sha(f)==meta[n]['source_sha256'],n
assert sha(a.no_path)=='a82c1b5fd392d72148d53992a860224ff3753cb2dc8909e9bdd1620e54ee1b88'
a.out.mkdir(parents=True,exist_ok=False);subprocess.run([sys.executable,str(here/'make-controls.py'),'--provider',str(a.provider),'--out',str(a.out/'inputs')],check=True)
env={k:v for k,v in os.environ.items()if k in {'PATH','HOME','TMPDIR','TMP','TEMP','LANG','LC_ALL','ELAN_HOME'}};cmd=[str(a.lake.resolve()),'env','lean']
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=a.mathlib,env=env,text=True).strip()==tool['mathlib_commit']
v=subprocess.check_output(cmd+['--version'],cwd=a.mathlib,env=env,text=True);assert tool['lean_commit']in v and tool['lean_version']in v
env['LEAN_PATH']=str(a.imports.resolve());report=[]
def run(label,module,src,extra,code,message):
 before=sha(src);dst=a.out/(label+'.elf');r=subprocess.run(cmd+['-DmaxHeartbeats=200000','--run',str(drivers[module].resolve()),str(src.resolve()),str(dst.resolve()),*extra],cwd=a.mathlib,env=env,capture_output=True,text=True)
 assert sha(src)==before;assert r.returncode==code,(label,r.stdout,r.stderr)
 assert (r.stdout if code==0 else r.stderr)==message,(label,r.stdout,r.stderr)
 assert not (r.stderr if code==0 else r.stdout)
 if code:assert not dst.exists()
 record={'label':label,'input_sha256':before,'request':extra,'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr,'output_sha256':sha(dst)if dst.exists()else None};report.append(record)
 (a.out/'report.json').write_text(json.dumps({'status':'running','runs':report},indent=2)+'\n');return dst
source={n:a.out/'inputs'/(n+'.elf')for n in ['provider','duplicate-path','got-alias-tag','got-alias-value']};source['no-path']=a.no_path
for n in source:
 bad=n in ['duplicate-path','no-path'];clear=n!='got-alias-tag'
 msg='uncaught exception: expected one trailing RPATH or RUNPATH\n'if bad else f'actualUseful=certified;meaning=true;gotClear={str(clear).lower()};gotSame={str(clear).lower()};targetBoundary=ok\n'
 run('raw-'+n,'ReviewRemovalMain',source[n],[],1 if bad else 0,msg)
for n in ['provider','got-alias-tag','got-alias-value']:
 bad=n=='got-alias-tag';msg='uncaught exception: runtime PLTGOT word overlaps removed path tag\n'if bad else 'literalJoint=certified;publicRemove=ok;pathMeaning=None;optionalGOT=retained\n'
 dst=run('joint-'+n,'JointRemovalMain',source[n],[],1 if bad else 0,msg)
 if not bad:assert dst.read_bytes()==(a.out/('raw-'+n+'.elf')).read_bytes()
removed=a.out/'raw-provider.elf';assert sha(removed)=='1ba398e0f24005dd6e2d4a41af9faf46efad162aa6ee42ce2eefeb02fed9a868'
for label,mode,text in [('restore','rpath','$ORIGIN/first'),('mode','runpath','$ORIGIN/first'),('wrong','rpath','different')]:
 bad=label=='wrong';dst=run(label,'ReactivateMain',removed,[mode,text],1 if bad else 0,'uncaught exception: residual string differs from requested path\n'if bad else '')
 if label=='restore':assert dst.read_bytes()==a.provider.read_bytes()
assert len(report)==11
(a.out/'report.json').write_text(json.dumps({'status':'pass','runs':report,'scope':'Actual source proof admissions, public removal, actual None meaning, conditional optional GOT, current-file reactivation. No native execution or full old Effect claim.'},indent=2)+'\n');print(a.out/'report.json')
