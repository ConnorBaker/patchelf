"""Cold-replay the fitted file law on the selected ordinary editor and test its original object license."""
import argparse
import importlib.util
import os
from pathlib import Path
import shutil
import struct
import tempfile

HERE=Path(__file__).resolve().parent
def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    m=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m
pub=load('publication',HERE.parent/'replay.py')
pkg=load('fitpkg',HERE.parents[2]/'check.py')
def check(work,args):
    pub.main(work,args)
    product=args.product or work/'editor'
    env=dict(os.environ,LEAN_PATH=str(work)+':'+str(product/'.lake/build/lib/lean'))
    def lean(*args,**kw):return pub.run('lean',*args,cwd=work,env=env,**kw)
    old=(HERE.parents[4]/'debug-source/scan-comparison/Equal.lean').read_text()
    (work/'Equal.lean').write_text(old.split('def oldScan')[0]+'end Editor.Dynamic\n')
    assert pub.digest(work/'Equal.lean')=='226a0eb0533bd4812591ac59910fc120347de95d299e182ab2db386c193920a8'
    for m in ('Objects','Probe'):shutil.copyfile(HERE/(m+'.lean'),work/(m+'.lean'))
    pub.run('patch','--fuzz=0','-s','Complete.lean',HERE/'complete.patch',cwd=work)
    for m in ('Equal','Objects','Probe','Complete'):
        lean('-DwarningAsError=true','-o',m+'.olean',m+'.lean')
    (work/'ObjectAudit.lean').write_text('import Complete\n#print axioms Fit.objects_frame\n#print axioms Fit.complete\n')
    lean('-DwarningAsError=true','-o','ObjectAudit.olean','ObjectAudit.lean')
    pub.run('leanchecker','--fresh','ObjectAudit',cwd=work,env=env)
    def probe(src,request,extra,expected):
        got=lean('--run','Probe.lean',src,request,*map(str,extra),text=True,capture_output=True).stdout.strip()
        assert got==expected,(src,request,extra,got,expected)
        print(src.name,request,*extra,got,flush=True)
    passed='license=true,original=0,emitted=0,equal=true'
    for src in [work/'moved/leading.so',work/'moved/directory.so']:
        for path in ['$ORIGIN/new','$ORIGIN/other']:probe(src,path,[],passed)
    gold=work/'gold.so'
    pub.run('cc','-x','c','-','-shared','-nostdlib','-fPIC','-fuse-ld=gold',
        '-Wl,--build-id=none,--enable-new-dtags,-rpath,'+pkg.OLD,'-o',gold,
        input=b'extern int provider(void); int current(void) { return provider(); }')
    b=gold.read_bytes()
    ss,ns=pkg.sections(b)
    strings=ss[ns['.symtab'][6]]
    idx=b.index(b'_DYNAMIC\0',strings[4],strings[4]+strings[5])+7
    dyn=ns['.dynamic']
    end=dyn[4]+dyn[5]-1
    alias=work/'alias.so'
    alias.write_bytes(b[:idx]+b'X'+b[idx+1:])
    probe(gold,pkg.NEW,[],passed)
    probe(alias,pkg.NEW,[],'license=true,original=1,emitted=1,equal=true')
    probe(gold,pkg.NEW,[idx,ord('X')],'license=false,original=0,emitted=1,equal=false')
    probe(alias,pkg.NEW,[idx,ord('C')],'license=false,original=1,emitted=0,equal=false')
    probe(gold,pkg.NEW,[end,81],passed)
    probe(alias,pkg.NEW,[end,81],'license=false,original=1,emitted=1,equal=false')
    # One source link changes: the static symbol names now come from the active dynamic pool.
    linked=bytearray(b)
    sh=struct.unpack_from('<Q',b,40)[0]
    step=struct.unpack_from('<H',b,58)[0]
    struct.pack_into('<I',linked,sh+step*ss.index(ns['.symtab'])+40,ns['.dynamic'][6])
    shared=work/'shared-gold.so'
    shared.write_bytes(linked)
    probe(shared,pkg.NEW,[],'license=false,original=1,emitted=1,equal=true')
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--product',type=lambda p:Path(p).resolve())
    parser.add_argument('--batteries',type=Path,default=Path.home()/'Packages/mathlib4/.lake/packages/batteries')
    args=parser.parse_args()
    args.posix=True
    with tempfile.TemporaryDirectory(prefix='patchelf-fitted-objects-') as tmp:check(Path(tmp),args)
