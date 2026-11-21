"""Replay the grouped CLI, direct equivalence controls, and a benign unversioned guest."""
import argparse, hashlib, importlib.util, json, os, shutil, struct, subprocess, tempfile
from pathlib import Path

here=Path(__file__).resolve().parent
def load(path,name):
    spec=importlib.util.spec_from_file_location(name,path)
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m

def main():
    p=argparse.ArgumentParser()
    for name in ['lean','lib','old','mc','ld','qemu','loader']:
        p.add_argument('--'+name,required=True,type=Path)
    p.add_argument('--record',action='store_true')
    a=p.parse_args()
    a.lean,a.lib,a.old=map(Path.resolve,(a.lean,a.lib,a.old))
    cases=load(here.parents[2]/'cases.py','cases')
    users=load(here.parents[1]/'pool-users/generate.py','users')
    scope=load(here.parent/'version-scope/patches.py','scope')
    result={}
    with tempfile.TemporaryDirectory() as temp:
        w=Path(temp)
        def run(*args,**kw):
            return subprocess.run(list(args),cwd=w,capture_output=True,text=True,**kw)
        (w/'Driver.lean').write_text('import Patchelf.Main\n')
        cases.sources(w)
        gold=json.loads((here.parents[3]/'results.json').read_bytes())['guarded']
        for key,argv,src in cases.operations():
            code,stdout,err,out=cases.run(a.lean,a.lib,w,argv,src)
            assert (stdout+f"STATUS {code}\n",err,out)==(cases.sections(gold['stdout'])[key],cases.sections(gold['stderr'])[key],gold['outputs'][key])
        result['historical']=13
        orig=(w/'i386').read_bytes()
        cmd=['--set-os-abi','linux','--force-rpath','--set-rpath','.6']
        for kind in ['indexed','indexed-short','weak','unused','unused-short','file','aux','partial','unselected']:
            data=bytearray(users.case(orig,'aux' if kind in ['partial','unselected'] else kind.split('-')[0]))
            if kind in ['partial','unselected']:data=scope.adjusted(data,kind)
            if kind.endswith('-short'):struct.pack_into('<I',data,struct.unpack_from('<I',data,32)[0]+6*40+20,16)
            (w/kind).write_bytes(data)
            status,_,error,out=cases.run(a.lean,a.lib,w,cmd,kind)
            accepted=kind.startswith('unused')
            assert status==int(not accepted) and out['sentinel']!=accepted,(kind,status,error)
            if not accepted:assert error=='patchelf: path edit changes an i386 version requirement or relocated import\n'
            result[kind]={'status':status,'sha256':out['sha256']}
        for kind in ['renumber','weak','wrong-hash','used-high','unused-cell']:
            (w/'changed').write_bytes(scope.adjusted(orig,kind))
            eq='equal' if kind in ['renumber','unused-cell'] else 'changed'
            check=run(a.lean,'--run',here/'Compare.lean','i386','changed',eq,env=dict(os.environ,LEAN_PATH=str(a.lib)),check=True)
            result['observer-'+kind]=check.stdout.strip()
        for s in ['dep','consumer','app']:
            run(a.mc,'-triple=i386-linux-gnu','-filetype=obj',here/(s+'.s'),'-o',s+'.o',check=True)
        run(a.ld,'-m','elf_i386','-shared','dep.o','-soname','libdep.so','-o','libdep.so',check=True)
        run(a.ld,'-m','elf_i386','-shared','consumer.o','-L.','-ldep','-soname','libconsumer.so','-rpath','.','-o','libconsumer.so',check=True)
        run(a.ld,'-m','elf_i386','app.o','-L.','-lconsumer','-rpath','.','-dynamic-linker','/lib/ld-linux.so.2','-o','app',check=True)
        (w/'guest/lib').mkdir(parents=True);shutil.copy(a.loader,w/'guest/lib/ld-linux.so.2')
        (w/'edited').mkdir()
        request=['--set-os-abi','linux','--set-rpath','.']
        for phase,lib,expected in [('253b',a.old,1),('combined',a.lib,0)]:
            status,_,err,out=cases.run(a.lean,lib,w,request,'libconsumer.so')
            assert status==expected and out['sentinel']==bool(expected),(phase,err)
            result['unversioned-'+phase]={'status':status,'error':err}
        shutil.copy(w/'out',w/'edited/libconsumer.so')
        for phase,lib,expected in [('source','.','./libconsumer.so'),('edited','edited:.','edited/libconsumer.so')]:
            guest=run(a.qemu,'-L','guest','-E','LD_LIBRARY_PATH='+lib,'-E','LD_DEBUG=bindings','./app')
            marker=f"binding file {expected} [0] to ./libdep.so [0]: normal symbol `answer'"
            assert guest.returncode==42 and marker in guest.stderr,guest.stderr
            result['guest-'+phase]={'exit':42,'binding':marker}
    dest=here/'results.json'
    if a.record: dest.write_text(json.dumps(result,indent=2)+'\n')
    else: assert json.loads(dest.read_bytes())==result
    print('13 historical and 9 additional CLI controls, 5 observation comparisons, 2 DSO commands and 2 guest runs passed.')

if __name__=='__main__':main()
