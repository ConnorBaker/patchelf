"""Use actual moved providers to compare flagged ADD with its computed SET."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os,subprocess as sp,sys,struct
ref,base,prop=map(lambda s:Path(s).resolve(),sys.argv[1:])
def run(*args,ok=True,env=None):
    env={k:v for k,v in os.environ.items() if k not in ['LD_LIBRARY_PATH','LD_PRELOAD']} | (env or {})
    return sp.run(args,check=ok,capture_output=True,text=True,env=env)
def loader(f,name='observe',env=None):
    r=run(sys.executable,'-c','import ctypes,sys; print(getattr(ctypes.CDLL(sys.argv[1]),sys.argv[2])())',f,name,ok=False,env=env)
    return None if r.returncode else int(r.stdout)
def read(f):
    b=f.read_bytes();t=struct.unpack_from('<Q',b,40)[0];n,k=struct.unpack_from('<HH',b,60)
    ss=[struct.unpack_from('<II4Q2I2Q',b,t+i*64) for i in range(n)];p=ss[k][4]
    named={b[p+s[0]:].split(b'\0',1)[0]:s for s in ss};dy=named[b'.dynamic'];st=ss[dy[6]];rows=[]
    for at in range(dy[4],dy[4]+dy[5],16):
        a,i=struct.unpack_from('<QQ',b,at)
        if not a:break
        if a in [15,29]:rows.append((a,i,b[st[4]+i:].split(b'\0',1)[0]))
    return b,named,dy,st,rows
with TemporaryDirectory(prefix='patchelf-existing-add-library-') as tmp:
    w=Path(tmp);old=w/'source';moved=w/'installed';alt=w/'env'
    for d in [old,moved,alt]:d.mkdir()
    dep='libpresentpathanswer.so';replacement='libaddupdateresult.so';c=w/'lib.c'
    def lib(d,value):
        d.mkdir(exist_ok=True);c.write_text(f'int answer(void){{return {value};}}')
        run('cc','-fPIC','-shared',c,'-Wl,-soname,'+dep,'-o',d/dep)
    for d in [old,moved]:lib(d/'resident',17);lib(d/'new',61)
    lib(alt,83)
    c.write_text('int answer(void){return 73;}')
    run('cc','-fPIC','-shared',c,'-Wl,-soname,'+replacement,'-o',moved/'new'/replacement)
    path='$ORIGIN/resident';component='$ORIGIN/new'
    for mode in ['exclusive','shared','present-empty','absent','cached']:
        oldpath={'absent':None,'present-empty':'','cached':str(old/'resident')}.get(mode,path)
        c.write_text('extern int answer(void);int observe(void){return answer();}')
        extra=[]
        if mode=='shared':
            a=w/'alias.S';a.write_text('.text\n.globl "$ORIGIN/resident"\n.type "$ORIGIN/resident",%function\n"$ORIGIN/resident":\n mov w0,#41\n ret\n.section .note.GNU-stack,"",%progbits\n')
            extra=[a]
        src=old/'source.so'
        run('cc','-fuse-ld=bfd','-fPIC','-shared',c,*extra,'-L'+str(old/'resident'),'-l:'+dep,*(['-Wl,-rpath,'+oldpath] if oldpath is not None else []),'-o',src)
        if mode=='cached':run(ref,'--build-resolution-cache',src)
        before,secs,dyn,pool,rows=read(src)
        assert (not rows)==(oldpath is None)
        original=loader(src);assert original==(17 if oldpath else None)
        if mode=='shared':assert loader(src,path)==41
        if mode=='cached':assert b'.note.nixos.ldcache' in secs
        prior_outputs={}
        matched=0
        for label,tool in [('upstream',ref),('selected',base),('proposed',prop)]:
            for operand in [component,'']:
                expected=(oldpath+':' if oldpath else '')+operand
                for force in [False,True]:
                    pair=[]
                    for op,value in [('ADD',operand),('SET',expected)]:
                        visible=[]
                        for pr in [False,True]:
                            f=moved/'output.so';f.write_bytes(b'sentinel')
                            cmd=['--no-clobber-old-sections']+(['--force-rpath'] if force else [])+(['--print-rpath'] if pr else [])
                            res=run(tool,*cmd,'--'+op.lower()+'-rpath',value,'--output',f,src,ok=False)
                            assert res.stdout==((oldpath or '')+'\n' if pr else '')
                            if res.returncode:
                                assert f.read_bytes()==b'sentinel';visible.append((res.returncode,None,res.stderr.strip()));continue
                            raw,outs,dy,st,after=read(f);assert [t[2] for t in after]==([expected.encode()] if expected or oldpath is not None else [])
                            if after:assert after[0][0]==(15 if force else 29)
                            assert run(tool,'--print-rpath',f).stdout==expected+'\n'
                            if mode=='shared':assert loader(f,path)==41
                            actual=loader(f)
                            want=17 if oldpath else (61 if operand else None);assert actual==want,(mode,op,actual,want)
                            assert loader(f,env={'LD_LIBRARY_PATH':str(alt)})==(want if force and want else 83)
                            if mode in ['exclusive','shared'] and operand==component:
                                occupied=moved/'resident'/dep;park=moved/'resident'/('withdrawn-'+dep);occupied.rename(park)
                                try:assert loader(f)==61
                                finally:park.rename(occupied)
                            original_text=None
                            if rows:
                                oldarea=slice(pool[4]+rows[0][1],pool[4]+rows[0][1]+len(rows[0][2])+1)
                                original_text=raw[oldarea].split(b'\0',1)[0].decode()
                                if mode in ['exclusive','shared'] and expected!=oldpath:
                                    span=slice(pool[4],pool[4]+pool[5]);expected_pool=bytearray(before[span])
                                    if mode=='exclusive':
                                        index=oldarea.start-pool[4];expected_pool[index:index+len(rows[0][2])]=b'X'*len(rows[0][2])
                                    assert raw[span]==bytes(expected_pool),(label,mode,op,raw[oldarea])
                                if mode=='shared':assert raw[oldarea]==before[oldarea]
                            note=secs.get(b'.note.nixos.ldcache')
                            if note and after and expected!=oldpath:
                                assert b'.note.nixos.ldcache' not in outs and not any(raw[note[4]:note[4]+note[5]])
                            visible.append((res.returncode,raw,(actual,original_text)))
                        assert visible[0]==visible[1]
                        key=(operand,force,op)
                        if label=='selected' and not visible[0][0]:prior_outputs[key]=visible[0][1]
                        if label=='proposed' and key in prior_outputs:
                            assert not visible[0][0] and visible[0][1]==prior_outputs[key];matched+=1
                        pair.append(visible[0])
                    same=pair[0]==pair[1];print(mode,label,repr(operand),'force',force,'status',[a[0] for a in pair],'equivalent',same,'ADD call/old file bytes or refusal',pair[0][2],flush=True)
                    if label in ['upstream','proposed']:assert same
            if mode in ['exclusive','shared']:
                joined=[]
                for op,value in [('add',component),('set',path+':'+component)]:
                    out=moved/'replaced.so';out.write_bytes(b'sentinel')
                    z=run(tool,'--no-clobber-old-sections','--print-rpath','--'+op+'-rpath',value,'--print-needed','--replace-needed',dep,replacement,'--output',out,src,ok=False)
                    assert z.stdout.startswith(path+'\n')
                    if not z.returncode:assert dep in z.stdout
                    if z.returncode:assert out.read_bytes()==b'sentinel'
                    else:
                        assert loader(out)==73 and run(tool,'--print-rpath',out).stdout==path+':'+component+'\n'
                        if mode=='shared':assert loader(out,path)==41
                    joined.append((z.returncode,out.read_bytes()))
                print(mode,label,'replace provider in same command', [a for a,_ in joined], 'equal',joined[0]==joined[1],flush=True)
                if label in ['upstream','proposed']:assert joined[0]==joined[1]
        print(mode,'same prior successful outputs',matched,'of',len(prior_outputs),flush=True)
