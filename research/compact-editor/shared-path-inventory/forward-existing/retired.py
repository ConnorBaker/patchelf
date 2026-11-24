from pathlib import Path
import json,struct,subprocess,sys
sys.path.insert(0,str(Path('editor/tests').resolve()))
from comparison import library,dynamic,sections,run
from rename import symbol_names

def probe(path, va):
    snippet = """import ctypes as c,json,sys
l=c.CDLL(sys.argv[1])
m=c.c_void_p()
f=c.CDLL(None).dlinfo
f.argtypes=[c.c_void_p,c.c_int,c.c_void_p]
assert not f(l._handle,2,c.byref(m))
base=c.c_void_p.from_address(m.value).value
print(json.dumps([l.observe(),c.string_at(base+int(sys.argv[2]),14).hex()]))
"""
    return json.loads(subprocess.check_output([sys.executable,'-c',snippet,path,str(va)]))

def main(root):
    old=b'a_symbol_name\0'
    src=root/'alias-input.so'
    library(src,'char a_symbol_name[4]; int observe(void){return a_symbol_name[0];}',
            '-Wl,--disable-new-dtags,-rpath=a_symbol_name')
    data=bytearray(src.read_bytes())
    rows=sections(data)[2]
    sym=next(s for s in rows if s[1]==11)
    st=rows[sym[6]]
    i=symbol_names(src,sections).index('a_symbol_name')
    idx,=struct.unpack_from('<Q',data,dynamic(data)[1][15][0])
    pos,va=st[4]+idx,st[3]+idx
    assert data[pos:pos+len(old)]==old
    cases=[]
    for width in [4,14]:
        struct.pack_into('<HQQ',data,sym[4]+sym[9]*i+6,sym[6],va,width)
        src.write_bytes(data)
        for exe in [root/'original',root/'direct']:
            out=root/'alias-output.so'
            run([exe,'--set-rpath','$ORIGIN/much-longer-private-path','--output',out,src])
            actual=out.read_bytes()[pos:pos+14]
            print(width,exe.name,actual,probe(out,va),flush=True)
            assert probe(out,va)==[97,actual.hex()]
            assert actual[:width]==old[:width]
            cases.append([width,exe.name,actual.hex()])
    assert cases[0][2]!=cases[1][2] and cases[2][2]==cases[3][2]
    (root/'retired.json').write_text(json.dumps(cases,indent=2)+'\n')
if __name__=='__main__': main(Path.cwd())
