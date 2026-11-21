import json,hashlib,os,subprocess
from pathlib import Path
from prepare import word
names=['original','upstream-input','after','nonzero','owner','watch','unbacked']
tools={'prior':[os.environ['PRIOR']], 'trial':['lean','--run','MainTrial.lean'], 'reference':[os.environ['REFERENCE']]}
def invoke(args):return subprocess.run(args,check=False,capture_output=True,text=True)
def digest(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def guest(f):return invoke([os.environ['QEMU'],'-L',str(Path('guest').resolve()),str(Path(f).resolve())])
result={}
for name in names:
    result[name]={'input':digest(name)}
    a=invoke(['lean','--run','Trial.lean',name,'staged-'+name])
    result[name]['acquire']=[a.returncode,a.stdout.strip(),a.stderr.strip()]
    for force in [False,True]:
        for label,tool in tools.items():
            key=label+('-forced' if force else '-ordinary')
            out=Path('.'.join([name,key,'elf']))
            out.write_bytes(b'sentinel');out.chmod(0o755)
            r=invoke(tool+['--set-os-abi','linux',*(['--force-rpath'] if force else []),'--set-rpath','$ORIGIN/libs','--output',str(out),name])
            row={'exit':r.returncode,'err':r.stderr.strip().replace(str(Path.cwd()),'<case>'),'sha':digest(out),'size':out.stat().st_size}
            if r.returncode==0 and name in ['original','upstream-input','after','watch']:
                g=guest(out);row['guest']=[g.returncode,g.stdout.strip().replace(str(Path.cwd()),'<case>'),g.stderr.strip().replace(str(Path.cwd()),'<case>')]
                ls=invoke([os.environ['QEMU'],str(Path('guest/lib/ld-linux.so.2').resolve()),'--list',str(out.resolve())]);row['origin_lookup']='libs/libc.so.6' in ls.stdout
                ob=invoke(['lean','--run','Compare.lean',name,str(out),'15' if force else '29'])
                if ob.returncode:raise RuntimeError(ob.stdout+ob.stderr)
                row['observed']=ob.stdout.strip()
                b=out.read_bytes();s=word(b,32);ss=int.from_bytes(b[46:48],'little'); sec=next(j for j in range(int.from_bytes(b[48:50],'little')) if word(b,s+j*ss+4)==6)
                pos=word(b,s+sec*ss+16);row['after_row']=b[pos+208] if pos+208<len(b) else None
            result[name][key]=row
    Path('results.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
