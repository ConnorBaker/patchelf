import ctypes, hashlib, json, os, pathlib, struct, subprocess, sys

if __name__ == '__main__':
    root, work, exe, cpp, old = (pathlib.Path(a).absolute() for a in sys.argv[1:6])
    root.mkdir(parents=True,exist_ok=True); work.mkdir(parents=True,exist_ok=True)
    dest = work/'run'; dest.mkdir(exist_ok=True)
def execute(*args):
    p=subprocess.run([os.fspath(x) for x in args],capture_output=True)
    return dict(rc=p.returncode,stdout=p.stdout.decode(errors='backslashreplace').strip(),stderr=p.stderr.decode(errors='backslashreplace').strip())
def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def elffile(p):
    b=p.read_bytes(); u=lambda fmt,off:struct.unpack_from('<'+fmt,b,off)
    phoff, shoff=u('QQ',32); phent,phnum,shent,shnum,shstr=u('5H',54)
    # symbol/dynamic sh_link/sh_info are each 32 bits
    sh=[u('IIQQQQIIQQ',shoff+shent*i) for i in range(shnum)]
    ph=[u('II6Q',phoff+phent*i) for i in range(phnum)]
    def rows(off,num):
        out=[]
        for i in range(num//16):
            k,v=u('QQ',off+16*i)
            if not k: break
            out.append((k,v))
        return out
    def c(buf,off):
        end=buf.find(b'\0',off)
        return None if end<0 else buf[off:end].hex()
    def decode(buf,rs):
        tags={1,14,15,29,0x6ffffefa,0x6ffffefb,0x6ffffefc,0x7ffffffd,0x7fffffff}
        return {'size':len(buf),'hex':buf.hex(),'refs':[[hex(k),i,c(buf,i)] for k,i in rs if k in tags]}
    ds=next(s for s in sh if s[1]==6)
    section=sh[ds[6]]
    ts=rows(ds[4],ds[5])
    named=decode(b[section[4]:section[4]+section[5]],ts)
    pd=next(s for s in ph if s[0]==2)
    tr=rows(pd[2],pd[5]); addr=dict(tr)[5]; size=dict(tr)[10]
    load=next(s for s in ph if s[0]==1 and s[3]<=addr and addr+size<=s[3]+s[5])
    begin=load[2]+addr-load[3]; runtime=decode(b[begin:begin+size],tr)
    sy=next(s for s in sh if s[1]==11)
    sympool=sh[sy[6]]; buf=b[sympool[4]:sympool[4]+sympool[5]]
    names=[]
    for off in range(sy[4],sy[4]+sy[5],sy[9]):
        i=u('I',off)[0]
        names.append({'index':i,'name':None if i==0 else c(buf,i)})
    return dict(linked=named,runtime=runtime,symbols=names), (ds,sy,section,shoff)
def call(inp,opt,label):
    p=dest/label;p.write_bytes(b'SENTINEL')
    r=execute(exe,*opt,'--output',p,inp)
    r['file']=p.name;r['digest']=digest(p)
    r['observations']=elffile(p)[0] if r['rc']==0 else None
    if r['rc']: assert p.read_bytes()==b'SENTINEL'
    return p,r
if __name__ == '__main__':
    if not (root/'one').is_file():
        (root/'empty.c').write_text('__attribute__((visibility("hidden"))) int package_marker(void) { return 17; }\n')
        (root/'provider.c').write_text('int patchelf_first_spelling_value(void) { return 73; }\n')
        assert execute('gcc','-shared','-fPIC','-nostdlib','-Wl,-s',root/'empty.c','-o',root/'one')['rc']==0
        (root/'pkg').mkdir(exist_ok=True)
        assert execute('gcc','-shared','-fPIC','-nostdlib',root/'provider.c','-o',root/'pkg/libpatchelf-first-spelling.so')['rc']==0
        _,(ds,_,pool,soff)=elffile(root/'one')
        for name,linked,mapped in [('both-zero',0,0),('section-zero',0,1),('runtime-zero',1,0)]:
            b=bytearray((root/'one').read_bytes())
            struct.pack_into('<Q',b,soff+ds[6]*64+32,linked)
            pos=next(x+8 for x in range(ds[4],ds[4]+ds[5],16) if struct.unpack_from('<Q',b,x)[0]==10)
            struct.pack_into('<Q',b,pos,mapped)
            (root/name).write_bytes(b)
    result={}
    provider=root/'pkg/libpatchelf-first-spelling.so'
    assert provider.is_file()
    for base in ('both-zero','one','section-zero','runtime-zero'):
        src=root/base
        orig=elffile(src)[0]
        data=dict(original=orig)
        for label,op in [('remove',['--remove-rpath']),('set-empty',['--set-rpath','']),('add-empty',['--add-rpath','']),('set',['--set-rpath','$ORIGIN/pkg']),('force',['--force-rpath','--set-rpath','/example']),('add',['--add-rpath','/example'])]:
            out,r=call(src,op,base+'-'+label);data[label]=r
            if label in ('remove','set-empty','add-empty'): assert digest(src)==digest(out)
            if label=='set' and r['rc']==0:
                (dest/'pkg').mkdir(exist_ok=True)
                (dest/'pkg'/provider.name).write_bytes(provider.read_bytes())
                link=dest/(base+'-linked'); clean=dest/(base+'-removed')
                q=execute(cpp,'--add-needed',provider.name,'--output',link,out)
                v=execute(sys.executable,'-c','import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).patchelf_first_spelling_value())',link)
                rm=execute(cpp,'--remove-rpath','--output',clean,link)
                absent=execute(sys.executable,'-c','import ctypes,sys; ctypes.CDLL(sys.argv[1])',clean)
                assert q['rc']==rm['rc']==v['rc']==0 and v['stdout']=='73' and absent['rc']!=0 and provider.name in absent['stderr']
                data['provider']=dict(link=q,value=v,remove=rm,after=absent)
            if label in ('set','force','add'):
                assert r['rc']==0
                obs=r['observations']; assert obs['linked']==obs['runtime'] and obs['symbols']==[{'index':0,'name':None}]
                raw=bytes.fromhex(obs['linked']['hex']); assert raw==b'\0'+op[-1].encode()+b'\0'
                assert obs['linked']['refs']==[[hex(15 if label=='force' else 29),1,op[-1].encode().hex()]]
        raw=b"./pkg-\xff"
        out,r=call(src,['--set-rpath',raw],base+'-raw')
        data['raw']=r
        assert r['rc']==0 and all(r['observations'][key]['refs']==[['0x1d',1,raw.hex()]] for key in ('linked','runtime'))
        result[base]=data
    base=root/'both-zero'
    for tag in (1,14,15,29,0x6ffffefa,0x6ffffefb,0x6ffffefc,0x7ffffffd,0x7fffffff,0x6000abcd):
        src=work/f'hidden-{tag:x}'
        b=bytearray(base.read_bytes()); _,(ds,*_)=elffile(base)
        hole=next(x for x in range(ds[4],ds[4]+ds[5],16) if struct.unpack_from('<Q',b,x)[0]==0)
        struct.pack_into('<QQ',b,hole,tag,1);src.write_bytes(b)
        _,r=call(src,['--set-rpath','/example'],f'bad-{tag:x}')
        assert r['rc']!=0
        result[f'hidden-{tag:x}']={'input':elffile(src)[0],'attempt':r}
        if tag==0x7fffffff:
            out=dest/'unguarded-filter'
            assert execute(old,'--set-rpath',provider,'--output',out,src)['rc']==0
            def mapped(p):
                return execute(sys.executable,'-c','import ctypes,sys,os; ctypes.CDLL(sys.argv[1]); print(any(sys.argv[2] in l for l in open("/proc/self/maps")),flush=True); os._exit(0)',p,provider)
            result['unprotected-filter']={'source':mapped(src),'emitted':mapped(out),'read':elffile(out)[0]}
    # A positive offset to the final NUL spells an actual empty name independently of st_name=0.
    p0=dest/'two-syms'
    assert execute('gcc','-shared','-fPIC','-nostdlib','-Wl,--hash-style=gnu',root/'provider.c','-o',p0)['rc']==0
    _,(ds,sy,section,_) = elffile(p0)
    for name,nameidx in [('none',0),('positive-empty',section[5]-1)]:
        data=bytearray(p0.read_bytes()); struct.pack_into('<I',data,sy[4]+sy[9],nameidx)
        p=dest/('sym-'+name); p.write_bytes(data)
        out,r=call(p,['--set-rpath','/example'],'sym-'+name+'-out')
        result['symbol-'+name]={'input':elffile(p)[0],'result':r}
        assert r['rc']==0 and r['observations']['symbols']==elffile(p)[0]['symbols']
        assert r['observations']['symbols'][1]['name']==(None if name=='none' else '')
    # Real dynamic strings distinguish a positive index at a NUL from an invalid index.
    for ix in (0,section[5]-1,section[5]):
        b=bytearray(p0.read_bytes())
        hole=next(o for o in range(ds[4],ds[4]+ds[5],16) if struct.unpack_from('<Q',b,o)[0]==0)
        struct.pack_into('<QQ',b,hole,0x7fffffff,ix)
        p=dest/f'filter-offset-{ix}';p.write_bytes(b)
        out,r=call(p,['--set-rpath','/example'],f'filter-offset-{ix}-out')
        assert r['rc']==0
        result[f'filter-offset-{ix}']={'input':elffile(p)[0],'result':r}
    (work/'controls.json').write_text(json.dumps(result,indent=2)+'\n')
    print({k:[v[c]['rc'] for c in ('set','add','force')] for k,v in result.items() if 'set' in v})
