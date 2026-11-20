#!/usr/bin/env python3
"""Replay actual source-only set plus full ordered projected-name readback."""
import argparse,hashlib,importlib.util,json,os,pathlib,signal,struct,subprocess,time
p=argparse.ArgumentParser()
for key in ['lake','mathlib','imports','sources','repo','apt','bluetooth','out']:p.add_argument('--'+key,type=pathlib.Path,required=True)
a=p.parse_args();a.out.mkdir(parents=True,exist_ok=False)
helper='research/dynamic-path-window/insertion/placement/comparison/runtime-symbol-runpath-choice-independent/fixtures.py'
raw=subprocess.check_output(['git','show','a875b963:'+helper],cwd=a.repo);hp=a.out/'fixtures.py';hp.write_bytes(raw);spec=importlib.util.spec_from_file_location('fixtures',hp);fx=importlib.util.module_from_spec(spec);spec.loader.exec_module(fx)
sha=lambda b:hashlib.sha256(b).hexdigest();apt=a.apt.read_bytes();blue=a.bluetooth.read_bytes();assert sha(apt)=='83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01';assert sha(blue)=='3d5253cf914dc5fc2f750fa91bd21b4dbb9fce71a7c604a1c26443e6bb9b9124'
f=fx.fixtures(apt);stored=bytearray(f['nonzero-empty']);struct.pack_into('<Q',stored,fx.sections(apt)[5][0]+32,72)
phoff=struct.unpack_from('<Q',apt,32)[0];ps=[struct.unpack_from('<IIQQQQQQ',apt,phoff+i*56) for i in range(struct.unpack_from('<H',apt,56)[0])];dy,=[x for x in ps if x[0]==2];tags={}
for t,v in struct.iter_unpack('<QQ',apt[dy[2]:dy[2]+dy[5]]):
 if t==0:break
 tags[t]=v
def at(va,width):
 owner,=[x for x in ps if x[0]==1 and x[3]<=va and va+width<=x[3]+x[5]];return owner[2]+va-owner[3]
def changed(pos,v):
 b=bytearray(apt);struct.pack_into('<Q',b,pos,v);return bytes(b)
main=at(tags[7],tags[8]);plt=at(tags[23],tags[2]);cases=[('apt',apt,'$ORIGIN/lib',True),('bluetooth-stored',blue,'libc.so.6',True),('short-fresh',f['short-count'],'$ORIGIN/lib',False),('short-stored',bytes(stored),'libc.so.6',True),('relative-large',changed(main+8,(0x7ffffffe<<32)|1027),'$ORIGIN/lib',True),('jump-large',changed(plt+8,(0x7ffffffe<<32)|1026),'$ORIGIN/lib',False),('unknown',changed(main+8,0x7fffffff),'$ORIGIN/lib',False)]
env={k:v for k,v in os.environ.items() if k in ['HOME','PATH','LANG','LC_ALL','TMPDIR']};env['LEAN_PATH']=str(a.imports.resolve())
def run(module,args,name):
 cmd=[str(a.lake.resolve()),'env','lean','--run',str((a.sources/(module+'.lean')).resolve()),*map(str,args)];start=time.monotonic();q=subprocess.Popen(cmd,cwd=a.mathlib,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,start_new_session=True)
 try:log,_=q.communicate(timeout=90);timedout=False
 except subprocess.TimeoutExpired:os.killpg(q.pid,signal.SIGKILL);log,_=q.communicate();timedout=True
 (a.out/(name+'.log')).write_bytes(log);return {'command':cmd,'exit':q.returncode,'timeout':timedout,'seconds':time.monotonic()-start,'stdout':log.decode()}
records=[]
for name,data,text,accept in cases:
 src=(a.out/(name+'.elf')).resolve();dst=(a.out/(name+'.out')).resolve();src.write_bytes(data);r=run('RelocationChoiceMain',[src,dst,text],name);r.update(case=name,source_sha256=sha(data),request_utf8_hex=text.encode().hex(),expected_accept=accept,output=dst.exists());assert sha(src.read_bytes())==sha(data)
 if dst.exists():r['target_sha256']=sha(dst.read_bytes());r['compare']=run('RelocationCompareMain',[src,dst],name+'-compare')
 r['pass']=(r['exit']==0)==accept and dst.exists()==accept and (not accept or 'same=true' in r['compare']['stdout']);records.append(r);(a.out/'report.json').write_text(json.dumps({'fixture_helper_sha256':sha(raw),'cases':records},indent=2)+'\n');print(name,r['pass'],flush=True)
assert all(r['pass'] for r in records)
