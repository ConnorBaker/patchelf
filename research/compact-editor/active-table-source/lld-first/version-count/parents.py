"""A version hierarchy with one physically shared parent-name reference."""
import argparse
import ctypes
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
from cases import DEF, DISJOINT, SHARED, SELECTED, SH, U32, sha, table

VERS = [('aa','ALPHA_1',11),('bb','BRAVO_2',22),('cc','CHARLIE_3',33)]


def observe(path):
    dl = ctypes.CDLL(None)
    lib = ctypes.CDLL(str(path))
    dl.dlvsym.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p]
    dl.dlvsym.restype = ctypes.c_void_p
    for name,version,value in VERS:
        ptr=dl.dlvsym(lib._handle,name.encode(),version.encode())
        assert ptr and ctypes.CFUNCTYPE(ctypes.c_int)(ptr)()==value
        assert not dl.dlvsym(lib._handle,name.encode(),b'MISSING_4')


def names(file):
    data = file.read_bytes()
    pos,size,count=table(data,DEF)
    sh=struct.unpack_from('<Q',data,40)[0]
    sw,sn=struct.unpack_from('<HH',data,58)
    hdr,=[s for i in range(sn) if (s:=SH.unpack_from(data,sh+sw*i))[1]==DEF]
    pool=SH.unpack_from(data,sh+sw*hdr[6])
    strings=data[pool[4]:pool[4]+pool[5]]
    rec=[]
    for _ in range(count):
        _,_,_,n,_,aux,delta=struct.unpack_from('<4H3I',data,pos)
        a=pos+aux
        vs=[]
        for j in range(n):
            idx,step=struct.unpack_from('<2I',data,a)
            vs.append((a,strings[idx:strings.index(0,idx)].decode()))
            assert (j+1==n)==(step==0)
            a+=step
        rec.append(vs)
        pos+=delta
    return rec


def check(shared,disjoint,w):
    (w/'family.c').write_text('int aa(void){return 11;}\nint bb(void){return 22;}\nint cc(void){return 33;}\n')
    (w/'family.map').write_text('ALPHA_1 { global: aa; local: *; };\n'
                               'BRAVO_2 { global: bb; } ALPHA_1;\n'
                               'CHARLIE_3 { global: cc; } ALPHA_1;\n')
    subprocess.run(['cc','-fuse-ld=bfd','-shared','-fPIC','family.c','-Wl,--version-script=family.map,-rpath,/old,-soname,libfamily.so','-o','family.so'],cwd=w,check=True)
    original=w/'family.so'
    rows=names(original)
    strings=[[s for _,s in r] for r in rows]
    assert strings==[['libfamily.so'],['ALPHA_1'],['BRAVO_2','ALPHA_1'],['CHARLIE_3','ALPHA_1']]
    b,c=rows[2],rows[3]
    assert b[1][0] != c[1][0]
    result={}
    assert sha(disjoint.read_bytes())==DISJOINT and sha(shared.read_bytes())==SHARED
    for case in ['original','shared','partial']:
        data=bytearray(original.read_bytes())
        src=w/(case+'.so')
        if case!='original': U32.pack_into(data,b[0][0]+4,c[1][0]-b[0][0]-(4 if case=='partial' else 0))
        if case=='partial': U32.pack_into(data,c[1][0],0)
        src.write_bytes(data)
        if case!='partial':
            subprocess.run([sys.executable,'-B',__file__,'--observe',src],check=True)
            visits=names(src)
            assert [[s for _,s in r] for r in visits]==strings
            assert (visits[2][1][0]==visits[3][1][0])==(case=='shared')
        result[case]={'source':sha(data)}
        for name,tool in [('selected',SELECTED),('disjoint',disjoint),('shared',shared)]:
            dest=w/'out'
            for op,val in [('rpath','/some/new/library/path'),('soname','ALPHA_1')]:
                obj=result[case].setdefault(name,{})
                dest.write_bytes(b'sentinel')
                v=subprocess.run([tool,'--set-'+op,val,'--output',dest,src],capture_output=True)
                good=case=='original' or (case=='shared' and name=='shared')
                assert (v.returncode==0)==good, (case,name,op,v.stderr)
                if good:
                    final_rows=names(dest)
                    assert [[s for _,s in r] for r in final_rows]==strings
                    parent_fields=[final_rows[i][1][0] for i in (2,3)]
                    assert (parent_fields[0]==parent_fields[1])==(case=='shared')
                    for offset,group in zip(parent_fields,(2,3)):
                        assert U32.unpack_from(dest.read_bytes(),offset)==U32.unpack_from(data,visits[group][1][0])
                    assert subprocess.check_output([tool,'--print-'+op,dest])==(val+'\n').encode()
                    subprocess.run([sys.executable,'-B',__file__,'--observe',dest],check=True)
                    obj[op]=sha(dest.read_bytes())
                else:
                    assert dest.read_bytes()==b'sentinel'
                    obj[op]=v.stderr.decode().strip()
        if case=='original':
            assert result[case]['selected']==result[case]['shared']==result[case]['disjoint']
    return result


if __name__=='__main__':
    if len(sys.argv)==3 and sys.argv[1]=='--observe':
        observe(Path(sys.argv[2]))
    else:
        parser=argparse.ArgumentParser(description=__doc__)
        parser.add_argument('candidate',type=Path)
        parser.add_argument('disjoint',type=Path)
        args=parser.parse_args()
        with tempfile.TemporaryDirectory(prefix='patchelf-verdaux-parent-') as tmp:
            print(json.dumps(check(args.candidate.resolve(),args.disjoint.resolve(),Path(tmp)),sort_keys=True,indent=2))
