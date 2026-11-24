"""Exercise both original versus staged DYNAMIC tables using the independent foreign layout."""
from pathlib import Path
import hashlib
import importlib.util
import inspect
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
STOCK = "2b4b49d36b62690860414dd127f567be4f1f3208"
def comparisons(work, env):
    src = HERE.parent/"active-storage/replay.py"
    spec = importlib.util.spec_from_file_location("placement",src)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    code = inspect.getsource(m.translate)
    # Cut before either row write, preserving the layout's actual STRTAB and STRSZ assignments.
    scope = m.__dict__.copy()
    exec(code[:code.index("    if front:")]+code[code.index("    return (header+"):],scope)
    def run(name,data,index,good=True):
        src, dst = work/(name+".elf"), work/(name+".out")
        src.write_bytes(data)
        out = subprocess.run(["lean","--run",HERE/"Case.lean",src,str(index),dst],env=env,cwd=work,capture_output=True,text=True)
        text = (out.stdout+out.stderr).strip()
        if (out.returncode == 0) != good: raise ValueError((name,text))
        print(name,text,flush=True)
        return (dst.read_bytes() if good else None,text)
    for name in ("alpha","ia64","mips","mipsel","powerpc","sh4","pie-powerpc","sparc"):
        raw = subprocess.check_output(["git","show",STOCK+":tests/no-rpath-prebuild/no-rpath-"+name],cwd=REPO)
        e = m.ELF(raw)
        mid = scope["translate"](e)
        if mid is None:
            print(name,"outside prefix layout"); continue
        idx = len(e.body(".dynstr"))
        _, txt = run(name+"-stock",raw,idx)
        assert "invalid string-table reference" in txt
        final, txt = run(name,mid,idx)
        assert final == m.translate(e) and m.RUNPATH in txt
        print("matched",hashlib.sha256(final).hexdigest(),flush=True)
        checked = subprocess.run(["lean","--run",HERE/"Actual.lean",work/(name+"-stock.elf"),work/(name+".elf"),
                                  str(idx),work/(name+".out")],cwd=work,env=env,capture_output=True,text=True)
        assert checked.returncode != 0 and "uninspected DYNAMIC readers" in checked.stderr
        print("registered stage",checked.stderr.strip(),flush=True)
        if name != "powerpc": continue
        view = m.ELF(mid)
        sec = view.named[".dynamic"]
        count = len(view.rows(view.body(".dynamic")))
        pos = sec[4]+count*8
        def put(b,p,*vals):
            struct.pack_into(">"+"I"*len(vals),b,p,*vals)
        noisy = bytearray(mid)
        put(noisy,pos,0,291,29,75)
        result, txt = run("old-operand-and-dormant-runpath",noisy,idx)
        assert result[pos:pos+16] == struct.pack(">IIII",29,idx,0,291) and "(0, 291)" in txt
        assert "path already present" in run("repeat-first",result,idx,False)[1]
        small = bytearray(mid)
        put(small,view.sh+view.ss.index(sec)*view.se+20,(count+1)*8)
        put(small,view.ph+next(i for i,p in enumerate(view.ps) if p[0]==2)*view.pe+16,(count+1)*8)
        assert "table capacity" in run("no-declared-spare",small,idx,False)[1]
        flagged = bytearray(mid)
        put(flagged,pos-8,0x6ffffdfd,1)
        changed, _ = run("preceding-posflag-numeric-only",flagged,idx)
        assert changed[pos:pos+8] == struct.pack(">II",29,idx)


def native_case(work, env, binary):
    # The symbol already has a real size and type. Only change its binding to this file's
    # DYNAMIC section/VA, in both its source tables. The guest reads through dlsym.
    ctl = work/"control.so"
    subprocess.run(["cc","-shared","-fPIC","-Wl,-soname,/foo","-x","c","-","-o",ctl],check=True,
                   input=b"unsigned char flag_byte=79; int package_value(void){return 37;}")
    src = HERE.parent/"active-storage/replay.py"
    spec = importlib.util.spec_from_file_location("layout",src)
    m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
    b = bytearray(ctl.read_bytes()); e = m.ELF(b)
    assert e.order=="<" and e.width==8
    dyn = e.named[".dynamic"]; ordinal = e.ss.index(dyn)
    for s in [x for x in e.ss if x[1] in (2,11)]:
        names = e.ss[s[6]][4]
        rows = [o for o in range(s[4],s[4]+s[5],s[9])
                if b[names+struct.unpack_from("<I",b,o)[0]:].split(b"\0",1)[0] == b"flag_byte"]
        assert len(rows)==1 and b[rows[0]+4]&15==1
        struct.pack_into("<HQ",b,rows[0]+6,ordinal,dyn[3])
    registered = work/"registered.so"; registered.write_bytes(b)
    idx = str(e.body(".dynstr").index(b"/foo\0"))
    for name,original,equal in [("control",ctl,False),("registered",registered,True)]:
        out = work/(name+".terminal")
        def lean(module,*args):
            return subprocess.check_output(["lean","--run",HERE/(module+".lean"),*args],env=env,cwd=work,text=True)
        print(lean("Case",original,idx,out).strip())
        print(lean("Actual",original,original,idx,out).strip())
        decisions = lean("Compare",original,out)
        print(decisions.strip())
        assert ("ordinary setter branch matches terminal bytes: true" in decisions) == equal
        assert "terminal matches terminal bytes: true" in decisions
        assert ("DYNAMIC prefix changes a retained reader" in decisions) == equal
        if binary:
            dest=work/(name+".edited")
            subprocess.run([binary,"--set-rpath","/foo","--output",dest,original],check=True)
            printed=work/(name+".printed")
            assert subprocess.check_output([binary,"--print-rpath","--set-rpath","/foo","--output",printed,original]) == b"\n"
            assert printed.read_bytes() == dest.read_bytes()
            assert subprocess.check_output([binary,"--print-rpath",dest]) == b"/foo\n"
            assert (dest.read_bytes()==out.read_bytes()) == equal
            if equal:
                for lib in [original,dest]:
                    probe = "import ctypes,sys; s=ctypes.CDLL(sys.argv[1]); print(ctypes.c_ubyte.in_dll(s,'flag_byte').value,s.package_value())"
                    answers = subprocess.check_output([sys.executable,"-c",probe,lib])
                    assert answers == b"14 37\n"
                    print(lib.name, "guest values", answers.decode().strip(),flush=True)
