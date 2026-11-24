"""Original file offset, section ownership and GNU package-tool controls."""
import hashlib,os,re,resource,shutil,struct,subprocess,sys
from pathlib import Path
from tempfile import TemporaryDirectory
sys.dont_write_bytecode=True
from layout import transform,split_sections
from package import make

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[5]
selected,elflint=map(lambda s:Path(s).resolve(),sys.argv[1:])
assert hashlib.sha256(selected.read_bytes()).hexdigest()=='a6708e5387e4040dd034ac4eded25a188ef666ab1f521330b5ebb0cfc69aad19'
def run(*args,cwd=None):
    return subprocess.run(args,capture_output=True,cwd=cwd)
def sections(raw):
    sh=struct.unpack_from('<Q',raw,40)[0]; se,sn,ns=struct.unpack_from('<HHH',raw,58)
    rows=[struct.unpack_from('<II4QII2Q',raw,sh+i*se) for i in range(sn)]; names=rows[ns][4]
    return {raw[names+s[0]:raw.index(0,names+s[0])].decode():s for s in rows}
def overlaps(raw):
    ss=sections(raw);p=ss['.dynstr']
    return [n for n,s in ss.items() if s!=p and s[1]!=8 and s[5] and max(s[4],p[4])<min(s[4]+s[5],p[4]+p[5])]
def spelling(raw):return [m.start() for m in re.finditer(b'a_symbol_name\0',raw)]
long=b'a_very_big_rpath_that_is_larger_than_original'
owners=['.rela.dyn','.rela.plt','.init','.plt','.text','.fini','.eh_frame_hdr','.eh_frame']
if __name__=='__main__':
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    with TemporaryDirectory(prefix='patchelf-file-alias-') as tmp:
        d=Path(tmp);shutil.copyfile(ROOT/'tests/shared-rpath.c',d/'shared-rpath.c')
        run('gcc',f'-fdebug-prefix-map={d}=/tmp/patchelf-final-options.YWDr6j6L/src/tests','-fpic','-g','-O2','-c','shared-rpath.c','-o','shared-rpath.o',cwd=d).check_returncode()
        run('gcc','-fpic','-g','-O2','-Wl,--disable-new-dtags','-shared','-L.','-Wl,-rpath=a_symbol_name','-o','stock.so','shared-rpath.o',cwd=d).check_returncode()
        stock=(d/'stock.so').read_bytes()
        assert hashlib.sha256(stock).hexdigest()=='bfb2742116f67b71ee1ecbbcd1af9902220736dc4584e39096ed37125a330e13'
        ss=sections(stock);pool=ss['.dynstr'];old_i=89
        offsets=spelling(stock)
        assert offsets==[0x349,0x1017d,0x10a31]
        for pos in offsets:
            origin=pos-old_i
            owned=[k for k,s in ss.items() if s[1]!=8 and s[4]<=origin<s[4]+s[5]]
            print('fixed-index file origin',hex(origin),owned)
        ordered=sorted((s[4],s[4]+s[5]) for s in ss.values() if s[1]!=8 and s[5] and s[4]>=pool[4])
        window=next(e for (_,e),(n,_) in zip(ordered,ordered[1:]) if n-e>=len(long)+1)
        assert window==0x678;print('first unclaimed consecutive window for long',hex(window),'crossed',owners)
        plain=transform(stock,long); variants=[('stock',stock),('original-alias',transform(stock,alias=True)),
                  ('gap',plain),('gap-alias',transform(stock,long,True)),('disjoint-copies',split_sections(plain))]
        for mode,raw in variants:
            f=d/(mode+'.so');f.write_bytes(raw)
            assert spelling(raw)==offsets and (not overlaps(raw) if mode in ('stock','original-alias','disjoint-copies') else overlaps(raw)==owners)
            dynamic=run('readelf','-dW',f);dynamic.check_returncode()
            before=mode in ('stock','original-alias')
            val=(b'a_symbol_name' if before else long)
            assert b'['+val+b']' in dynamic.stdout and b'a_symbol_name' in run('nm','-D',f).stdout
            lint=run(elflint,'--gnu-ld',f)
            assert lint.returncode==int(mode=='disjoint-copies')
            if lint.returncode: assert b'call frame search table reference' in lint.stdout
            printed=run(selected,'--print-rpath',f)
            if mode in ('gap','gap-alias'): assert printed.returncode and b'overlapping ELF owners' in printed.stderr
            else: assert printed.returncode==0 and printed.stdout==val+b'\n'
            dst=d/'preserved-output';dst.write_bytes(b'keep')
            changed=run(selected,'--set-rpath',long+b'__even_larger','--output',dst,f)
            assert (changed.returncode==0)==before
            if not before: assert dst.read_bytes()==b'keep'
            clone=d/'objcopy.so'
            obj=run('objcopy',f,clone);obj.check_returncode()
            if mode=='gap': assert all(n.encode() in obj.stderr for n in owners)
            print(mode,'overlap',len(overlaps(raw)),'raw',len(spelling(raw)),'elflint',lint.returncode,
                  'selected print',printed.returncode,'repeat',changed.stderr.decode().strip() or 'success',
                  'objcopy diagnostic lines',len(obj.stderr.splitlines()))
        shutil.copyfile(HERE/'client.c',d/'client.c')
        source=make(d); changed=b'$ORIGIN/relocated-provider'
        def guest(f):
            reply=run(sys.executable,'-B',HERE/'package.py',f,cwd=d)
            reply.check_returncode()
            import ast
            return ast.literal_eval(reply.stdout.decode())
        for name,path,alias in [('source',None,False),('alias',None,True),('edit',changed,False),('both',changed,True)]:
            new=d/'client-test.so';new.write_bytes(transform(source,path,alias))
            winner,difference,*reads=guest(new)
            assert winner==(47 if path else 23) and difference==(0x30000 if alias else 0)
            assert reads==[b'a_symbol_name\0'.hex()]*3
            print('native getter',name,'provider',winner,'address difference',hex(difference),'three readings',reads[0])
