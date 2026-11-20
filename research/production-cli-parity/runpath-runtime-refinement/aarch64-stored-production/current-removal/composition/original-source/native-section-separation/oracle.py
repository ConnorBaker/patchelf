"""Observe the two original sources and each normal publisher with both printers and glibc."""
import argparse,hashlib,json,os,re,struct,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for key in ('cases','out','cli','cpp','lean','comparison'):
    p.add_argument('--'+key,type=Path,required=True)
a=p.parse_args();a.out.mkdir(exist_ok=False)
def call(cmd,**kw):
    r=subprocess.run(cmd,capture_output=True,text=True,timeout=25,**kw)
    return {'code':r.returncode,'stdout':r.stdout.strip(),'stderr':r.stderr.strip()}
def inspect(file,original):
    b=file.read_bytes()
    phoff=struct.unpack_from('<Q',b,32)[0];cnt=struct.unpack_from('<H',b,56)[0]
    ps=[struct.unpack_from('<IIQQQQQQ',b,phoff+56*i) for i in range(cnt)]
    dyn=next(x for x in ps if x[0]==2)
    rows=[]
    for j in range(dyn[2],dyn[2]+dyn[5],16):
        tag,idx=struct.unpack_from('<QQ',b,j)
        if not tag:break
        rows.append((tag,idx))
    sht=struct.unpack_from('<Q',b,40)[0];ns=struct.unpack_from('<H',b,60)[0]
    sh=[struct.unpack_from('<IIQQQQIIQQ',b,sht+64*i) for i in range(ns)]
    section=next(s for s in sh if s[1]==6)
    pool=dict(rows)[5]
    load,=[p for p in ps if p[0]==1 and p[3]<=pool<p[3]+p[5]]
    pos=load[2]+pool-load[3]
    path=[(tag,i,b[pos+i:].split(bytes(1),1)[0].decode()) for tag,i in rows if tag in (15,29)]
    g=call([file,'--version'],env=dict(os.environ,LD_DEBUG='libs'))
    return {'sha256':hashlib.sha256(b).hexdigest(),'headerRuntimePath':path,
      'loaderPaths':list(dict.fromkeys(re.findall(r'search path=(.*?)\s+\(RUNPATH from file .*?\)',g['stderr']))),
      'loaderStatus':g['code'],'version':g['stdout'],
      'loaderFailure':g['stderr'].splitlines()[-1].replace(str(file),'INPUT') if g['code'] else None,
      'dynamicDeclarations':{'program':[dyn[2],dyn[3],dyn[5]],'section':[section[4],section[3],section[5]]},
      'declaredRead':call([a.lean,'--run',a.comparison,original,file,'GLIBCXX_3.4.32']),
      'leanPrint':call([a.cli,'--print-rpath',file]),'cppPrint':call([a.cpp,'--print-rpath',file]),
      'readelf':[l.strip() for l in call(['readelf','-dW',file])['stdout'].splitlines() if '(RUNPATH)' in l]}
rows={}
for d in sorted(a.cases.glob('decoy-*')):
    inp=d/'input'; row={'input':inspect(inp,inp)}
    for label,binary in [('cpp',a.cpp),('lean',a.cli)]:
        dst=a.out/(d.name+'-'+label);dst.write_bytes(b'untouched')
        cmd=call([binary,'--set-rpath','GLIBCXX_3.4.32','--output',dst,inp])
        row[label]={'command':cmd}
        if cmd['code']==0:
            dst.chmod(0o755);row[label]['output']=inspect(dst,inp)
    rows[d.name]=row
(a.out/'results.json').write_text(json.dumps(rows,indent=2)+'\n')
