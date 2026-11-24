"""GNU linked package, embedded directory, and independent original-location readers."""
from pathlib import Path
import hashlib
import os
import struct
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
REF='2b4b49d36'
GUEST=r"""
import ctypes as C,hashlib,sys
class Info(C.Structure): _fields_=[('name',C.c_char_p),('base',C.c_void_p),('symbol',C.c_char_p),('addr',C.c_void_p)]
lib=C.CDLL(sys.argv[1])
buf=(C.c_ubyte*1024).in_dll(lib,'phdr_buf')
neighbor=(C.c_ubyte*16).in_dll(lib,'buf')
info=Info()
assert C.CDLL(None).dladdr(C.cast(buf,C.c_void_p),C.byref(info))
value=lib.observed() if hasattr(lib,'observed') else 0
def digest(raw):return hashlib.sha256(raw).hexdigest()
print(digest(bytes(buf)),digest(C.string_at(info.base+int(sys.argv[2]),int(sys.argv[3]))),bytes(neighbor).hex(),value)
"""


def elf(b):
    ph,sh=struct.unpack_from('<QQ',b,32)
    pw,pn,sw,sn,si=struct.unpack_from('<5H',b,54)
    assert pw==56 and sw==64
    ps=[(i,struct.unpack_from('<II6Q',b,i)) for i in range(ph,ph+pw*pn,pw)]
    ss=[(i,struct.unpack_from('<II4QII2Q',b,i)) for i in range(sh,sh+sw*sn,sw)]
    names=ss[si][1][4]
    named={b[names+r[0]:].split(b'\0',1)[0].decode():(i,r) for i,r in ss}
    return ps,ss,named


def compile_inputs(d):
    for name in ['pht-collision.c','pht-collision.ld','pht-collision.sh']:
        (d/name).write_bytes(subprocess.check_output(['git','-C',HERE,'show',REF+':tests/'+name]))
    subprocess.run(['cc','-fPIC','-nostdlib','-shared','-x','c','-','-o',d/'libfoo.so'],
                   input='int observed(void){return 23;}',text=True,check=True)
    (d/'interp.c').write_text('__asm__(".pushsection .interp,\\"a\\"\\n.asciz \\"/old/ld\\"\\n.popsection");\n')
    for name,options in [('raw',[]),('all',['interp.c','-Wl,--no-as-needed','-L'+str(d),'-lfoo','-Wl,-rpath,'+str(d)])]:
        subprocess.run(['cc','-g','-O2','-nostdlib','-shared','-fPIC','-Wl,-Tpht-collision.ld',
                        'pht-collision.c',*options,'-o',name+'.so'],cwd=d,check=True)
    probe=d/'relation'
    subprocess.run(['cc',HERE/'relation.c','-ldl','-o',probe],check=True)
    return probe


def embed(src,name,tail=False,symbol=True,case='normal'):
    b=bytearray(src.read_bytes())
    ps,ss,ns=elf(b)
    ph,_=ps[0]; width=56*len(ps)
    ent,buffer=ns['.pht']
    start=buffer[4]+buffer[5]-width
    assert start+width==ns['.adjacent_data'][1][4]
    b[start:start+width]=b[ph:ph+width]
    struct.pack_into('<Q',b,32,start)
    if tail:
        stop=(len(b)+47)//16*16
        assert stop%4096<3900
        b.extend(bytes(stop+256-len(b)))
    else: stop=None
    for i,p in elf(b)[0]:
        if p[0]==6: struct.pack_into('<QQQ',b,i+8,start,start,start)
        if stop and p[0]==1 and p[2]==0: struct.pack_into('<QQ',b,i+32,stop,stop)
    if not symbol:
        for _,s in ss:
            if s[1] not in (2,11): continue
            for i in range(s[4],s[4]+s[5],s[9]):
                if b.startswith(b'phdr_buf\0',ss[s[6]][1][4]+struct.unpack_from('<I',b,i)[0]):
                    b[i+4]&=0xf0
    if case=='different-origin': struct.pack_into('<Q',b,ent+16,buffer[3]+1)
    if case=='one-uncovered': struct.pack_into('<Q',b,ent+32,buffer[5]-1)
    name.write_bytes(b)


def observe(env,probe,file):
    raw=file.read_bytes(); s=elf(raw)[2]['.pht'][1]
    d=hashlib.sha256(raw[s[4]:s[4]+s[5]]).hexdigest()
    y=subprocess.check_output([sys.executable,'-c',GUEST,file,str(s[3]),str(s[5])],env=env,text=True).split()
    h=subprocess.check_output([probe,file],env=env,text=True).strip()
    return d,*y,h


def run(tool,opts,src,out):
    out.write_bytes(b'unpublished')
    q=subprocess.run([tool,*opts,'--output',out,src],capture_output=True)
    if q.returncode: assert out.read_bytes()==b'unpublished'
    return q


def check(d,base,weak,pool,common,cpp):
    env=dict(os.environ,LD_LIBRARY_PATH=str(d)); probe=compile_inputs(d)
    add=['--add-needed','libfoo.so']
    for name,tail,symbol,case in [('official',False,True,'normal'),('tail-object',True,True,'normal'),
                                ('tail-name',True,False,'normal'),('nearly',False,False,'one-uncovered'),
                                ('different',False,False,'different-origin')]:
        src=d/(name+'.so'); embed(d/'raw.so',src,tail,symbol,case)
        before=observe(env,probe,src)
        assert before[3]=='7a'*16 and before[4]=='0' and 'tail_in_buf 1 ends_at_neighbor 1' in before[5]
        if case=='different-origin': assert before[0]!=before[2]
        elif case=='normal': assert before[0]==before[1]==before[2]
        for role,tool in [('base',base),('weak',weak),('pool',pool),('common',common),('C++',cpp)]:
            out=d/'next.so'; action=run(tool,add,src,out)
            if role=='base' or (role in ('common','pool') and case!='normal') or (role=='weak' and case=='one-uncovered'):
                assert action.returncode and b'overlapping ELF owners' in action.stderr,(role,name,action)
                print(name,role,'refuses overlapping owners and preserves sentinel')
                continue
            assert not action.returncode,(role,name,action.stderr)
            assert subprocess.check_output([tool,'--print-needed',out])==b'libfoo.so\n'
            after=observe(env,probe,out)
            assert after[3:5]==('7a'*16,'23')
            mismatch=(name=='tail-name' and role=='weak')
            if case=='normal': assert (before[:3]!=after[:3])==mismatch
            print(name,role,'old file/object/mapped section unchanged',before[:3]==after[:3],after[5],'provider',after[4])
    for case in ['normal','different-origin']:
        f=d/('multi-'+case+'.so'); embed(d/'all.so',f,symbol=False,case=case)
        before=observe(env,probe,f)
        for opts in [['--add-debug-tag'],['--no-default-lib'],['--build-resolution-cache'],['--set-interpreter','/slightly/longer/loader']]:
            for label,tool in [('base',base),('pool',pool),('common',common)]:
                o=d/'edited.so'; r=run(tool,opts,f,o)
                if label=='base' or case!='normal':
                    assert r.returncode, (label,opts,case)
                    print(case,label,opts[0],r.stderr.decode().strip())
                else:
                    obs=observe(env,probe,o)
                    assert obs[:5]==before[:5] and obs[4]=='23', (label,opts,obs,before)
                    data=o.read_bytes(); tab=elf(data)[2]
                    if opts[0]=='--add-debug-tag':
                        row=tab['.dynamic'][1]; assert any(struct.unpack_from('<Q',data,i)[0]==21 for i in range(row[4],row[4]+row[5],16))
                    elif opts[0]=='--no-default-lib':
                        assert b'NODEFLIB' in subprocess.check_output(['readelf','-dW',o])
                    elif opts[0]=='--build-resolution-cache':
                        row=tab['.note.nixos.ldcache'][1]; assert bytes(d/'libfoo.so') in data[row[4]:row[4]+row[5]]
                    else: assert subprocess.check_output([tool,'--print-interpreter',o])==b'/slightly/longer/loader\n'
                    print(case,label,opts[0],'original reads kept,',obs[5])
    # On this source the following ten bytes of the original string pool are
    # already zero, privately file-backed, and inside the same existing LOAD.
    # Extend its two size fields, then let the ordinary command intern the name.
    src=d/'official.so'; data=bytearray(src.read_bytes()); ps,ss,ns=elf(data)
    dyn=ns['.dynamic'][1]; i,st=ss[dyn[6]]
    pos=st[4]+st[5]; extra=b'libfoo.so\0'; stop=pos+len(extra)
    assert not any(data[pos:stop]) and all(r[1]==8 or r[4]>=stop or r[4]+r[5]<=pos for _,r in ss)
    assert any(r[0]==1 and r[2]<=pos and stop<=r[2]+r[5] and r[3]-r[2]==st[3]-st[4] for _,r in ps)
    assert all(r[0]==1 or r[2]>=stop or r[2]+r[5]<=pos for _,r in ps)
    assert ss[0][0]>=stop or ss[-1][0]+64<=pos
    assert ps[0][0]>=stop or ps[-1][0]+56<=pos
    word,=[j+8 for j in range(dyn[4],dyn[4]+dyn[5],16) if struct.unpack_from('<Q',data,j)[0]==10]
    data[pos:stop]=extra
    for j in [i+32,word]: struct.pack_into('<Q',data,j,st[5]+len(extra))
    interned=d/'interned.so'; interned.write_bytes(data); o=d/'fitted.so'
    assert run(common,add,interned,o).returncode==0
    assert subprocess.check_output([common,'--print-needed',o])==b'libfoo.so\n'
    before=observe(env,probe,src); after=observe(env,probe,o)
    assert before[:4]==after[:4] and before[5]==after[5] and after[4]=='23'
    print('same original and request, witnessed pool extension preserves file bytes, mapped bytes, neighbor and active PHT sharing',after[5])
    # Run the unmodified Automake script with its actual relative tool entry.
    for label,tool in [('base',base),('common',common),('C++',cpp)]:
        where=d/('official-'+label); test=where/'tests'; command=where/'src'
        test.mkdir(parents=True); command.mkdir()
        (command/'patchelf').symlink_to(tool); (test/'pht-collision.so').write_bytes((d/'raw.so').read_bytes())
        (test/'pht-collision.sh').write_bytes((d/'pht-collision.sh').read_bytes())
        (test/'pht-collision.sh').chmod(0o755)
        result=subprocess.run(['./pht-collision.sh'],cwd=test,capture_output=True)
        assert result.returncode==(label=='base'),(label,result)
        print('pinned official script',label,result.returncode)
if __name__=='__main__':
    ts=[Path(s).resolve() for s in sys.argv[1:]]
    print('SHA-256',*[hashlib.sha256(t.read_bytes()).hexdigest() for t in ts])
    with tempfile.TemporaryDirectory() as td: check(Path(td),*ts)
