"""Compare the two ordinary Main implementations on marked GNU ELF files."""
import hashlib, json, os, subprocess, sys, tarfile
from pathlib import Path

def public(sdk,old,new,fixtures,work):
    clean={k:v for k,v in os.environ.items() if k not in ['LD_PRELOAD','LD_AUDIT','LD_LIBRARY_PATH','PATCHELF_DEBUG']}
    runner=work/'MainOnly.lean'
    runner.write_text('import Patchelf.Main\n')
    commands=[['set-soname','new'],['set-soname','libsample.so'],['set-soname',''],
              ['set-os-abi','42'],['--set-soname','new'],['--print-soname']]
    def native(file):
        return subprocess.run([file],cwd=work,env=clean,capture_output=True,timeout=10).returncode
    def glibc(file):
        r=subprocess.run([sys.executable,'-IS','-c','import ctypes as c,sys;print(c.c_ubyte.in_dll(c.CDLL(sys.argv[1]),"sampled").value)',file],capture_output=True,env=clean)
        return [r.returncode,r.stdout.decode().strip()]
    sha=lambda b:hashlib.sha256(b).hexdigest()
    def meanings(file):
        rows=subprocess.check_output(['readelf','-Wd',file],text=True,env=clean)
        return dict(sha=sha(file.read_bytes()),exec=native(file),glibc=glibc(file),
           soname=[s.rsplit('[',1)[-1].split(']')[0] for s in rows.splitlines() if '(SONAME)' in s])
    result={}
    with tarfile.open(fixtures) as packet:
        for case in ['base','duplicate']:
            source=work/case;source.write_bytes(packet.extractfile(case).read());source.chmod(0o755)
            result[case]={'original':meanings(source),'cases':[]}
            for argv in commands:
                effects=[];emissions=[]
                for impl in [old,new]:
                    output=work/'result';output.write_bytes(b'existing');output.chmod(0o755)
                    if len(argv)==1:params=[*argv,source]
                    elif argv[0].startswith('--'):params=[*argv,'--output',output,source]
                    else:params=[argv[0],'--output',output,*argv[1:],source]
                    env=clean|{'LEAN_PATH':str(impl)}
                    p=subprocess.run([sdk/'lean','--run',runner,*params],cwd=work,env=env,capture_output=True,text=True,timeout=60)
                    item={'status':p.returncode,'out':p.stdout.replace(str(work),'WORK'),'err':p.stderr.replace(str(work),'WORK')}
                    emissions.append(output.read_bytes())
                    if emissions[-1][:4]==b'\x7fELF':
                        item.update(meanings(output))
                        item['mode']=oct(output.stat().st_mode&0o777)
                        check=subprocess.run([sdk/'lean','--run',runner,'validate',output],cwd=work,env=env,capture_output=True)
                        item['validate']=check.returncode
                    else:item['sentinel']=emissions[-1].decode()
                    effects.append(item)
                assert effects[0]==effects[1] and emissions[0]==emissions[1],(case,argv,effects)
                result[case]['cases'].append([argv,effects[0]])
    return result

if __name__=='__main__':
    sdk,old,new,packet,work,dest=map(lambda t:Path(t).resolve(),sys.argv[1:])
    dest.write_text(json.dumps(public(sdk,old,new,packet,work),indent=2)+'\n')
