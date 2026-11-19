import pathlib,struct,subprocess,os,json,hashlib
w=pathlib.Path(__file__).resolve().parent; b=bytearray(pathlib.Path('/tmp/patchelf-stripped-true-runtime/original-true').read_bytes()); phoff=struct.unpack_from('<Q',b,32)[0]; n=struct.unpack_from('<H',b,56)[0]; ps=[struct.unpack_from('<IIQQQQQQ',b,phoff+56*i) for i in range(n)]; d=[p for p in ps if p[0]==2];assert len(d)==1;off=d[0][2];rows=[]
for i in range(d[0][5]//16):
 t,v=struct.unpack_from('<QQ',b,off+16*i)
 if t==0:break
 rows.append((off+16*i,t,v))
g=[r for r in rows if r[1]==3];assert len(g)==1
cases={}; absent=b.copy();struct.pack_into('<Q',absent,g[0][0],0x70000003);cases['absent']=(absent,'pltgot=none',0)
dup=b.copy();other=next(r for r in rows if r[1]!=3);struct.pack_into('<Q',dup,other[0],3);cases['duplicate']=(dup,'ambiguous runtime dynamic selector',1)
unmapped=b.copy();struct.pack_into('<Q',unmapped,g[0][0]+8,2**63);cases['unmapped']=(unmapped,'',1)
env=dict(os.environ,LEAN_PATH=str(w/'imports'));[env.pop(k,None) for k in ['LD_PRELOAD','LD_AUDIT','LD_LIBRARY_PATH']];report=[]
for label,(data,expect,fail) in cases.items():
 p=w/(label+'.elf');p.write_bytes(data);cmd=['/tmp/patchelf-lean-toolchains/lean-4.36.0-rc2-linux_aarch64/bin/lake','env','lean','--run',str(w/'RuntimeGOTMain-jg1afbbh/RuntimeGOTMain.lean'),str(p)];r=subprocess.run(cmd,cwd='/home/connorbaker/Packages/mathlib4',env=env,capture_output=True,text=True);assert bool(r.returncode)==bool(fail) and expect in r.stdout+r.stderr
 report.append({'case':label,'input':str(p),'sha256':hashlib.sha256(data).hexdigest(),'command':cmd,'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr})
(w/'controls.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
