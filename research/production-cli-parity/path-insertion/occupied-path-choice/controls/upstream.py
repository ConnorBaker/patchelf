import argparse,hashlib,json,os,struct,subprocess,sys
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('orig','out','prod','oracle','lean'):p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args();o=a.out.resolve();o.mkdir(exist_ok=False)
b=a.orig.read_bytes();u=struct.unpack_from
ph,sh=u('<QQ',b,32);ps,pn,ss,sn=u('<4H',b,54)
DP,=[ph+i*ps for i in range(pn) if u('<I',b,ph+i*ps)[0]==2]
DS,=[sh+i*ss for i in range(sn) if u('<I',b,sh+i*ss+4)[0]==6]
off,va=u('<QQ',b,DP+8);stop=next(i for i in range(off,off+512,16) if u('<Q',b,i)[0]==0)
sha=lambda b:hashlib.sha256(b).hexdigest()
def cmd(args,**kw): return subprocess.run(args,capture_output=True,**kw)
exe=a.prod/'.lake/build/bin/patchelf'
env=os.environ|{'LEAN_PATH':str(a.prod/'.lake/build/lib/lean')+':'+str(a.prod/'.lake/packages/Cli/.lake/build/lib/lean')}
probe=Path(__file__).resolve().with_name('Spare.lean')
inputs=[];cases={}
for name,pt,sht in [('complete-terminator',448,512),('partial-padding',449,512),('split-padding',1088,512),('both-short',448,448),('both-spare',464,464),('unequal-spare',464,512),('original',512,512)]:
    data=bytearray(b);struct.pack_into('<QQ',data,DP+32,pt,pt);struct.pack_into('<Q',data,DS+32,sht)
    src=o/name;src.write_bytes(data);src.chmod(0o755);inputs.append(src)
    record={'input':sha(data),'pt':pt,'sht':sht,'native_before':cmd([src]).returncode,'writers':{}}
    for label,tool in [('selected',exe),('upstream',a.oracle)]:
        dst=o/(name+'-'+label)
        c=cmd([tool,'--debug','--set-rpath',b'\xff','--output',dst,src]);assert c.returncode==0 and src.read_bytes()==data
        body=dst.read_bytes();assert cmd([tool,'--print-rpath',dst],check=True).stdout==b'\xff\n'
        assert cmd([dst]).returncode==0
        record['writers'][label]={'output':sha(body),'size':len(body),'class_debug':b'using class-indexed DYNAMIC path realization' in c.stderr,'native_after':0}
    cases[name]=record
run=cmd([a.lean,'--run',probe,*inputs],env=env,text=True,check=True);lines=run.stdout.splitlines();assert len(lines)==4*len(cases)
for j,rec in enumerate(cases.values()):rec['actual_source_probes']=lines[4*j:4*j+4]
loads=[u('<II6Q',b,ph+i*ps) for i in range(pn) if u('<I',b,ph+i*ps)[0]==1]
summary={'source':sha(b),'PT_header':DP,'SHT_header':DS,'dyn_offset':off,'dyn_va':va,'stop_offset':stop,'two_rows_hex':b[stop:stop+32].hex(),'LOADs':loads,'selected':sha(exe.read_bytes()),'upstream':sha(a.oracle.read_bytes()),'cases':cases}
(o/'results.json').write_text(json.dumps(summary,indent=2)+'\n')
