"""A source package with three original-address consumers and a real PLT import."""
from pathlib import Path
import os,struct,subprocess as sp,sys,runpy
p=Path(__file__).resolve().parent
d=Path(os.environ['SCRATCH'])
r=Path(os.environ['PROJECT_ROOT'])
m=runpy.run_path(str(r/'research/compact-editor/shared-path-inventory/replay.py'))
grow=runpy.run_path(str(p/'interior.py'))['grow']
def run(*argv):return sp.check_output(argv,cwd=d)
s=d/'getters.S'; oldasm=m['ASM'];asm=oldasm
for getter,symbol in [('private_rela','rela_byte'),('private_plt','plt_byte')]:
    asm+=oldasm.replace('private_path',getter).replace('path_byte',symbol)
s.write_text(asm)
run('cc','-fPIC','-c',s,'-o',d/'getters.o')
for dirname,val in [('a_symbol_name',23),('new-provider',47)]:
    where=d/dirname;where.mkdir(exist_ok=True)
    (d/'provider.c').write_text(f'int supplied(void){{return {val};}}\n')
    run('cc','-fPIC','-shared','-Wl,-soname,libtestprovider.so',d/'provider.c','-o',where/'libtestprovider.so')
c=d/'client.c';c.write_text('int a_symbol_name; extern int supplied(void); int foo(void){return a_symbol_name+supplied();}\n')
src=d/'client.so';idx=0
for _ in range(5):
    run('cc','-fPIC','-g','-O2','-shared','-Wl,--disable-new-dtags,-rpath=a_symbol_name',f'-Wl,--defsym,path_byte=ADDR(.dynstr)+{idx}',
        '-Wl,--defsym,rela_byte=ADDR(.rela.dyn)','-Wl,--defsym,plt_byte=ADDR(.rela.plt)',d/'getters.o',c,
        '-L'+str(d/'a_symbol_name'),'-ltestprovider','-o',src)
    j=m['pool'](src)[1]
    if idx==j:break
    idx=j
run('objcopy','--strip-symbol=path_byte','--strip-symbol=rela_byte','--strip-symbol=plt_byte',src)
out=d/'newclient.so'; val='$ORIGIN/new-provider';out.write_bytes(grow(src.read_bytes(),val))
def readings(f):
    code="""import ctypes as c,os,sys
l=c.CDLL(sys.argv[1],mode=int(sys.argv[2])); print(l.foo(),end=' ')
for p in (l.private_path,l.private_rela,l.private_plt):
 p.restype=c.c_void_p
 print(c.string_at(p(),14).hex(),end=' ')
"""
    for mode in (os.RTLD_LAZY,os.RTLD_NOW):
        x=run(sys.executable,'-c',code,f,str(mode)).decode().split()
        print(f.name,mode,*x)
        yield x
before=list(readings(src));after=list(readings(out))
assert before[0]==before[1] and after[0]==after[1]
assert before[0][0]=='23' and after[0][0]=='47'
assert before[0][1:3]==after[0][1:3] and before[0][3]!=after[0][3]
# Enroll each declaration separately at exactly that same original address.
ss=m['sections'](src.read_bytes())[2]
record=m['pool'](src)[3]
for target in [b'.rela.dyn', b'.rela.plt']:
    raw=bytearray(src.read_bytes()); tab=ss[struct.unpack_from('<H',raw,62)[0]][4]
    i,n=next((i,s) for i,s in enumerate(ss) if raw[tab+s[0]:raw.index(0,tab+s[0])]==target)
    struct.pack_into('<HQQ',raw,record+6,i,n[3],14)
    src2=d/'observed.so';src2.write_bytes(raw);out2=d/'out-observed.so';out2.write_bytes(grow(bytes(raw),val))
    def registered(f):
        code="import ctypes as c,sys;l=c.CDLL(sys.argv[1]);print(bytes((c.c_ubyte*14).in_dll(l,'a_symbol_name')).hex())"
        return run(sys.executable,'-c',code,f).decode().strip()
    before_obj,after_obj=registered(src2),registered(out2)
    print(target.decode(),before_obj,after_obj)
    assert (before_obj==after_obj)==(target==b'.rela.dyn')
    if target==b'.rela.dyn':
        # The old storage now lies within the expanded .dynstr. Rebind the
        # section index so the declared object's value and extent are valid.
        published=bytearray(out2.read_bytes())
        sections=m['sections'](published)[2]
        k,pool=next((k,v) for k,v in enumerate(sections) if published[tab+v[0]:published.index(0,tab+v[0])]==b'.dynstr')
        assert pool[3]<=n[3] and n[3]+14<=pool[3]+pool[5]
        struct.pack_into('<H',published,record+6,k)
        bound=d/'object-with-owner.so';bound.write_bytes(published)
        assert registered(bound)==before_obj
        print('section rebinding',i,k,'retained',before_obj)
