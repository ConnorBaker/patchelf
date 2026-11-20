from pathlib import Path
import json, subprocess, sys, os, struct, hashlib
source, tried, upstream, joint, request, gdbcmd, output = map(Path,sys.argv[1:])
root=output.resolve()
root.mkdir(exist_ok=True)
def run(*args,now=False):
 env=dict(os.environ)
 if now:env['LD_BIND_NOW']='1'
 done=subprocess.run(list(map(str,args)),capture_output=True,text=True,env=env)
 return dict(code=done.returncode,stdout=done.stdout,stderr=done.stderr)
def take(r):
 if r['code']:raise RuntimeError(r)
 return r
def digest(b):return hashlib.sha256(b).hexdigest()
def view(b):
 def q(off):return struct.unpack_from('<Q',b,off)[0]
 def h(off):return struct.unpack_from('<H',b,off)[0]
 ph=[struct.unpack_from('<IIQQQQQQ',b,q(32)+i*h(54)) for i in range(h(56))]
 rows={key:val for tag in ph if tag[0]==2 for key,val in struct.iter_unpack('<QQ',b[tag[2]:tag[2]+tag[5]]) if key}
 poolVA,sz=rows[5],rows[10]
 owner,=[s for s in ph if s[0]==1 and s[3]<=poolVA and poolVA+sz<=s[3]+s[5]]
 poolPos=owner[2]+poolVA-owner[3]
 rpath=rows.get(29, rows.get(15))
 result=dict(phoff=q(32),phnum=h(56),programRows=ph,shoff=q(40),pool=dict(va=poolVA,offset=poolPos,size=sz,loadFlags=owner[1],requested=b[poolPos+rpath:poolPos+sz].split(b'\x00',1)[0].decode()),gap=digest(b[3612:64792]),consumerPayloads=[(s[0],s[1],s[2],s[5],digest(b[s[2]:s[2]+s[5]])) for s in ph if s[0] in (3,4,0x6474e550,0x6474e553,0x600000fb)])
 return result
cases={'original':source,'tail':tried}
for name,exe in [('upstream',upstream),('joint',joint)]:
 dest=root/name
 take(run(exe,'--set-rpath',request.read_text(),'--output',dest,source))
 cases[name]=dest
original=source.read_bytes()
report={}
for name,path in list(cases.items()):
 dest=root/(name+'.stripped')
 take(run('strip','-o',dest,path))
 cases[name+'.stripped']=dest
for name,path in cases.items():
 path.chmod(path.stat().st_mode|0o100) if path!=source else None
 b=path.read_bytes()
 v=view(b)
 r=dict(sha256=digest(b),length=len(b),rawOldCount=b.count(b'/old'),rawRequestCount=b.count(request.read_bytes()),**v)
 strings=take(run('strings','-a',path))['stdout'].splitlines()
 r['stringsOldCount']=strings.count('/old')
 r['stringsRequestCount']=strings.count(request.read_text())
 r['publicPrint']=take(run(joint,'--print-rpath',path))['stdout'].rstrip('\n')
 for mode in [False,True]:
    g=run(path,'3612','application-owned-bytes-read-by-the-running-ELF',now=mode)
    r['now' if mode else 'lazy']=g
 if name in ('original','tail','tail.stripped','joint','upstream'):
    g=run('gdb','-nx','-q','-batch','-x',gdbcmd,path)
    r['memory']=[json.loads(x[6:]) for x in g['stdout'].splitlines() if x.startswith('PHASE ')]
    if len(r['memory'])!=2: r['debugFailure']=g
 report[name]=r
(root/'results.json').write_text(json.dumps(report,indent=2)+'\n')
for key,r in report.items():print(key,r['phnum'],r['lazy']['code'],r['now']['code'],r['gap']==report['original']['gap'],r['pool']['loadFlags'],r.get('memory',[]))
