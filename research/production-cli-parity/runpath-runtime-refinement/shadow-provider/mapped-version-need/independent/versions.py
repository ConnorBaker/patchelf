"""Run a mapped-only GNU version dependency with two auxiliary constraints under the i386 loader."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import struct
import subprocess

def digest(b): return hashlib.sha256(b).hexdigest()
def elf_hash(b):
    h=0
    for c in b:
        h=(h<<4)+c
        g=h&0xf0000000
        h=(h^(g>>24))&~g
    return h
def main():
    p=argparse.ArgumentParser()
    for k in ['source','cli','qemu','guest','assembler','linker','host_libs','out']:
        p.add_argument('--'+k.replace('_','-'),type=Path,required=True)
    p.add_argument('--fixed',action='store_true',help='require successful correctly associated publication on the ordinary single-needed witness')
    a=p.parse_args()
    root=a.out.resolve()
    root.mkdir()
    (root/'a').mkdir()
    env={'PATH':os.defpath,'LC_ALL':'C','LD_LIBRARY_PATH':str(a.host_libs.resolve())}
    def build(name,ret,two):
        s=root/(name+'.s');o=s.with_suffix('.o');m=s.with_suffix('.map');lib=root/(name+'.so')
        s.write_text(f'.globl choice, anchor\n.type choice,@function\n.type anchor,@function\n.text\nchoice:\n movl ${ret},%eax\n ret\nanchor:\n ret\n.section .note.GNU-stack,"",@progbits\n')
        m.write_text('VER_1 { global: choice; local: *; };\n'+('VER_2 { global: anchor; } VER_1;\n' if two else ''))
        subprocess.run([a.assembler,'--32','-o',o,s],env=env,check=True)
        subprocess.run([a.linker,'-m','elf_i386','-shared','--version-script',m,'-o',lib,o],env=env,check=True)
        return lib.read_bytes()
    old=build('old',35,True);compatible=build('both',88,True);missing=build('only-first',88,False)
    (root/'a/libchoice.so').write_bytes(old)
    original=a.source.read_bytes()
    assert original[0x5008:0x5015]==b'libchoice.so\0' and original[0x5034:0x503a]==b'VER_1\0'
    def guest(path):
        r=subprocess.run([a.qemu,'-L',a.guest,path],cwd=root,capture_output=True,timeout=8,env={'PATH':os.defpath,'LC_ALL':'C'})
        return r.returncode,r.stderr.decode('utf-8','replace').replace(str(root),'$WORK')
    def rows(b,d):
        out=[]
        for j in range(d,d+160,8):
            k,val=struct.unpack_from('<II',b,j)
            if k==0:break
            out.append((k,val,j))
        return out
    def put(b,p,val): struct.pack_into('<I',b,p,val)
    def read(b):
        def string(ix):return b[0x5000+ix:b.index(0,0x5000+ix)].decode()
        v,n,ix,ax,nxt=struct.unpack_from('<HHIII',b,0x55a0)
        aux=[]
        for i in range(min(n,8)):
            h,fl,version,at,more=struct.unpack_from('<IHHII',b,0x55a0+ax)
            aux.append([h,fl,version,at,string(at),more])
            if not more:break
            ax+=more
        return {'file':[ix,string(ix)],'count':n,'aux':aux,
                'linked_needed':[x for k,x,_ in rows(b,0x3f54) if k==1],
                'mapped_needed':[x for k,x,_ in rows(b,0x6f54) if k==1],
                'linked_has_version':any(k==0x6ffffffe for k,_,_ in rows(b,0x3f54))}
    # The alternate filename uses the exact pool bytes that the second
    # Vernaux requires. It occurs at index31 in the linked pool, 58 in the mapped one.
    def source(duplicate):
        b=bytearray(original);b[0x101f:0x1025]=b'VER_2\0';b[0x503a:0x5040]=b'VER_2\0'
        sz=next(p for k,_,p in rows(b,0x6f54) if k==10);put(b,sz+4,64)
        struct.pack_into('<H',b,0x55a2,2);put(b,0x55bc,16)
        struct.pack_into('<IHHII',b,0x55c0,elf_hash(b'VER_2'),0,3,58,0)
        if duplicate:
            for d in (0x3f54,0x6f54):
                struct.pack_into('<II',b,d+len(rows(b,d))*8,1,8)
        return b
    cases={}
    for name,duplicate in [('one',False),('duplicate',True)]:
        b=source(duplicate);src=root/name;src.write_bytes(b);src.chmod(0o755)
        alt=root/'a/VER_2';alt.write_bytes(compatible)
        assert guest(src)[0]==35,(name,guest(src))
        repaired=b.copy()
        for d,ix in ((0x3f54,31),(0x6f54,58)):
            for k,x,j in rows(b,d):
                if k==1 and x==8:put(repaired,j+4,ix)
        put(repaired,0x55a4,58)
        expected=root/(name+'.reference');expected.write_bytes(repaired);expected.chmod(0o755)
        assert guest(expected)[0]==88
        alt.write_bytes(missing);bad=guest(expected)
        assert bad[0]==1 and 'VER_2' in bad[1] and 'not found' in bad[1],bad
        alt.write_bytes(compatible)
        out=root/(name+'.out');out.write_bytes(b'sentinel');out.chmod(0o755)
        r=subprocess.run([a.cli,'--replace-needed','libchoice.so','VER_2','--output',out,src],capture_output=True,timeout=20)
        obj={'source':digest(b),'source_read':read(b),'reference':digest(repaired),'reference_read':read(repaired),
             'reference_guest':88,'wrong_provider':bad,'edit':r.returncode,'edit_error':r.stderr.decode().strip()}
        if r.returncode==0:
            c=out.read_bytes();obj.update(output=digest(c),output_read=read(c),guest=guest(out),exact=c==repaired)
            if a.fixed and not duplicate:
                assert obj['guest'][0]==88 and obj['output_read']==obj['reference_read'],obj
        else:
            assert out.read_bytes()==b'sentinel'
            if a.fixed and not duplicate: raise ValueError(obj)
        assert src.read_bytes()==b;cases[name]=obj
    # Independently vary a count vs chain termination. These are malformed
    # inputs, so do not attribute their loader exit to any ABI guarantee.
    for name,change in [('aux-short',('u32',0x55bc,0)),('aux-out-of-range',('u32',0x55bc,0xfffffff0)),('outer-count',('u32',0x6fd0,2))]:
        b=source(False);_,pos,value=change
        if name=='outer-count':pos=next(j+4 for k,_,j in rows(b,0x6f54) if k==0x6fffffff)
        put(b,pos,value);src=root/name;src.write_bytes(b);out=root/(name+'.out');out.write_bytes(b'sentinel');out.chmod(0o755)
        r=subprocess.run([a.cli,'--replace-needed','libchoice.so','VER_2','--output',out,src],capture_output=True,timeout=20)
        cases[name]={'source':digest(b),'edit':r.returncode,'error':r.stderr.decode().strip(),'untouched':out.read_bytes()==b'sentinel'}
        assert src.read_bytes()==b
    loaders=[]
    def observe(label, edit, provider):
        data=bytearray((root/'one.reference').read_bytes())
        for fmt,pos,x in edit:struct.pack_into(fmt,data,pos,x)
        f=root/'chain';f.write_bytes(data);f.chmod(0o755)
        (root/'a/VER_2').write_bytes(provider)
        rc,err=guest(f);loaders.append(dict(case=label,code=rc,error=err))
        return rc,err
    for count in [0,1,2]:
        for step in [0,16]:
            for key,lib in [('both',compatible),('only-first',missing)]:
                rc,err=observe(f'count={count} next={step} {key}',
                    [('<H',0x55a2,count),('<I',0x55bc,step)],lib)
                assert rc==(1 if key=='only-first' and step else 88)
    rc,err=observe('second requirement weak with missing version',[('<H',0x55c4,2)],missing)
    assert rc==88
    rc,err=observe('wrong second hash with correct version name',[('<I',0x55c0,elf_hash(b'VER_2')+1)],compatible)
    assert rc==1 and 'VER_2' in err
    rc,err=observe('second requirement overwrites index selected by choice',[('<H',0x55c6,2)],compatible)
    assert rc==127 and 'choice' in err and 'VER_2' in err,(rc,err)
    # Keep the former provider loaded via k's own DT_NEEDED. A stale vn_file
    # can then pass the wrong object's version checks without any loader error.
    marker=root/'keep.s';marker.write_text('.globl keep\n.text\nkeep: ret\n.section .note.GNU-stack,"",@progbits\n')
    obj=root/'keep.o'
    subprocess.run([a.assembler,'--32','-o',obj,marker],env=env,check=True)
    subprocess.run([a.linker,'-m','elf_i386','-shared','-soname','k','-rpath','$ORIGIN',
        '--no-as-needed','-L'+str(root/'a'),'-o',root/'a/k',obj,'-l:libchoice.so'],env=env,check=True)
    b=source(False)
    for d,st in ((0x3f54,0x1000),(0x6f54,0x5000)):
        struct.pack_into('<II',b,d+8*len(rows(b,d)),1,37)
        b[st+37:st+39]=b'k\0'
    src=root/'transitive';src.write_bytes(b);src.chmod(0o755)
    edited=root/'transitive.out';edited.write_bytes(b'sentinel');edited.chmod(0o755)
    cmd=[a.cli,'--replace-needed','libchoice.so','VER_2','--output',edited,src]
    r=subprocess.run(cmd,capture_output=True,timeout=20);assert r.returncode==0,r.stderr
    wanted=b.copy()
    for at,ix in ((0x3f58,31),(0x6f58,58),(0x55a4,58)):put(wanted,at,ix)
    reference=root/'transitive.ref';reference.write_bytes(wanted);reference.chmod(0o755)
    transitive={}
    for name,lib in [('both',compatible),('missing_second',missing)]:
        (root/'a/VER_2').write_bytes(lib)
        sx,ex,rx=guest(src),guest(edited),guest(reference)
        assert sx[0]==35 and rx[0]==(88 if name=='both' else 1)
        if a.fixed: assert ex[0]==rx[0] and read(edited.read_bytes())==read(wanted)
        transitive[name]={'source':sx,'edit':ex,'reference':rx}
    assert src.read_bytes()==b
    cases['transitive']={'source':digest(b),'keep':digest((root/'a/k').read_bytes()),
        'edit':digest(edited.read_bytes()),'reference':digest(wanted),'worlds':transitive}
    expected_base='7bf3b27d2a055e11924bfaa19464ce1e25d27a96c094db690d151e8463b2e38d'
    assert digest(original)==expected_base
    pins={k:digest(getattr(a,k).read_bytes()) for k in ['cli','qemu','assembler','linker']}
    pins['guest_loader']=digest((a.guest/'lib/ld-linux.so.2').read_bytes())
    print(json.dumps({'pins':pins,'base':digest(original),'providers':{'source':digest(old),'both':digest(compatible),'missing_second':digest(missing)},'cases':cases,'loader_controls':loaders},indent=2))
if __name__=='__main__':main()
