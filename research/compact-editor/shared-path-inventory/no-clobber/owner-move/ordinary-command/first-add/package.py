"""Run a pathless GNU library with moved providers and compare observed ADD and SET file actions."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os,subprocess as sp,sys,struct
ref,base,proposed=map(lambda arg:Path(arg).resolve(),sys.argv[1:])
def run(*args,check=True,lib=None):
    env={k:v for k,v in os.environ.items() if k not in ['LD_LIBRARY_PATH','LD_PRELOAD']}
    if lib:env['LD_LIBRARY_PATH']=str(lib)
    return sp.run(args,capture_output=True,text=True,check=check,env=env)
def call(f,lib=None):
    result=run(sys.executable,'-c','import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).call())',f,lib=lib,check=False)
    return None if result.returncode else int(result.stdout)
def areas(data):
    st=struct.unpack_from('<Q',data,40)[0];n,names=struct.unpack_from('<HH',data,60)
    ss=[struct.unpack_from('<II4Q2I2Q',data,st+64*i) for i in range(n)]
    ds=next(s for s in ss if s[1]==6);return [slice(s[4],s[4]+s[5]) for s in [ds,ss[ds[6]]]]
def tag(f):
    value=run('readelf','-Wd',f).stdout
    return next((t for t in ['RUNPATH','RPATH'] if '('+t+')' in value),None)
def opts(force,pr):
    return ['--no-clobber-old-sections']+(['--force-rpath'] if force else [])+(['--print-rpath'] if pr else [])
with TemporaryDirectory(prefix='patchelf-add-path-library-') as tmp:
    w=Path(tmp);old=w/'old';other=w/'env';moved=w/'pkg';new=moved/'new'
    for d in [old,other,new]:d.mkdir(parents=True)
    name='libfirstaddtest.so';c=w/'provider.c'
    for d,v in [(old,17),(other,83),(new,61)]:
        c.write_text(f'int provider(void){{return {v};}}')
        run('cc','-shared','-fPIC',c,'-Wl,-soname,'+name,'-o',d/name)
    c.write_text('extern int provider(void);int call(void){return provider();}');src=old/'client.so'
    run('cc','-fuse-ld=bfd','-shared','-fPIC',c,'-L'+str(old),'-l:'+name,'-o',src)
    original=src.read_bytes();fixed=areas(original);path='$ORIGIN/new'
    assert call(src,old)==17 and call(src) is None and tag(src) is None
    for label,tool in [('upstream',ref),('frozen',base),('proposed',proposed)]:
        dest=moved/'client.so'
        for force in [False,True]:
            for value in [path,'']:
                pairs=[]
                for op in ['set','add']:
                    outs=[]
                    for pr in [False,True]:
                        dest.write_bytes(b'sentinel')
                        r=run(tool,*opts(force,pr),'--'+op+'-rpath',value,'--output',dest,src,check=False)
                        b=dest.read_bytes();outs.append((r.returncode,b))
                        assert r.stdout==('\n' if pr else '')
                        if r.returncode:
                            assert label=='frozen' and op=='add' and value and b==b'sentinel';continue
                        assert run(tool,'--print-rpath',dest).stdout==value+'\n'
                        assert tag(dest)==(('RPATH' if force else 'RUNPATH') if value else None)
                        if label!='upstream':assert all(b[a]==original[a] for a in fixed)
                        assert call(dest)==(61 if value else None)
                        assert call(dest,other)==(61 if value and force else 83)
                    assert outs[0]==outs[1];pairs.append(outs[0])
                eq=pairs[0]==pairs[1];print(label,'force',force,'operand',repr(value),'set/add status',[x[0] for x in pairs],'identical',eq,flush=True)
                assert eq==(label!='frozen' or not value)
        for op in ['add','set']:
            f=w/'inplace.so';f.write_bytes(original);stamp=1_000_000_000;os.utime(f,ns=(stamp,stamp))
            r=run(tool,*opts(False,False),'--'+op+'-rpath','',f);print(label,'empty',op,'same bytes',f.read_bytes()==original,'rewrote',f.stat().st_mtime_ns!=stamp,flush=True)
        empty_tag=w/'present-empty.so'
        run('cc','-fuse-ld=bfd','-shared','-fPIC',c,'-L'+str(old),'-l:'+name,'-Wl,-rpath,','-o',empty_tag)
        assert tag(empty_tag)=='RUNPATH'
        for op in ['add','set']:
            f=w/'inplace.so';f.write_bytes(empty_tag.read_bytes());os.utime(f,ns=(stamp,stamp))
            run(tool,*opts(False,False),'--'+op+'-rpath','',f)
            assert f.read_bytes()==empty_tag.read_bytes() and f.stat().st_mtime_ns==stamp
            print(label,'present-empty',op,'same bytes and mtime',flush=True)
        for args,outcome in [(['--add-rpath','wrong','--add-rpath',path],path),(['--set-rpath','wrong','--add-rpath',path],None)]:
            dest.write_bytes(b'sentinel');r=run(tool,*opts(False,False),*args,'--output',dest,src,check=False)
            assert (r.returncode==0)==(outcome is not None and label!='frozen')
            if not r.returncode:assert run(tool,'--print-rpath',dest).stdout==outcome+'\n' and call(dest)==61
            else:assert dest.read_bytes()==b'sentinel'
            print(label,'repeated argv',args,'status',r.returncode,flush=True)
        run(tool,*opts(False,False),'--set-rpath',path,'--output',dest,src)
        for operand in [path,'']:
            for flagged in [False,True]:
                for op in ['add','set']:
                    rerun=moved/'repeat.so';rerun.write_bytes(b'sentinel')
                    r=run(tool,*(['--no-clobber-old-sections'] if flagged else []),'--'+op+'-rpath',operand,'--output',rerun,dest,check=False)
                    val=run(tool,'--print-rpath',rerun).stdout.rstrip('\n') if not r.returncode else None
                    print(label,'existing',op,repr(operand),'keep',flagged,'status',r.returncode,'path',repr(val),flush=True)
                    if r.returncode:assert rerun.read_bytes()==b'sentinel'
                    else:assert val==(path+':'+operand if op=='add' else operand)
