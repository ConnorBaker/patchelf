"""Change the elected SONAME with an independent named table and a live operand byte."""
from pathlib import Path
import struct
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

repo = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(repo / "theory/tests"))
import soname_choice as choice

def sections(raw):
    _, ss = choice.READERS["rows"](raw)
    shstr = ss[struct.unpack_from("<H",raw,62)[0]][1][4]
    return {bytes(choice.READERS["spelling"](raw,shstr+s[0])):(row,s) for row,s in ss}

def roles(work, selected, broader):
    choice.check(work,selected,True)
    root = work/"A"
    # The stock neighbor holds lane 1. Lane 2 has value zero at both indices.
    high = bytearray((root/"neighbor.bin").read_bytes())
    _, ss = choice.READERS["rows"](high)
    matched = 0
    for _,s in ss:
        if s[1] not in (2,11): continue
        origin = ss[s[6]][1][4]
        for p in range(s[4],s[4]+s[5],24):
            idx = struct.unpack_from("<I",high,p)[0]
            if choice.READERS["spelling"](high,origin+idx) == b"watched":
                value = struct.unpack_from("<Q",high,p+8)[0]
                struct.pack_into("<Q",high,p+8,value+1)
                matched += 1
    assert matched == 2
    (root/"high").write_bytes(high)
    for src, held in [(root/"private.bin",42), (root/"high",0)]:
        data = src.read_bytes()
        _,pool = sections(data)[b".dynstr"]
        shadow = root/"pool.copy"
        shadow.write_bytes(data[pool[4]:pool[4]+pool[5]])
        base = root/"two-pools"
        sp.run(["objcopy","--add-section",f".shadow={shadow}",src,base],check=True)
        for spoiled in (91,298):
            b = bytearray(base.read_bytes())
            ss = sections(b)
            orig,real = ss[b".dynstr"]
            extra,copy = ss[b".shadow"]
            struct.pack_into("<I",b,orig,copy[0])
            struct.pack_into("<II",b,extra,real[0],3)
            pos = copy[4]+spoiled
            assert b[pos:pos+len(choice.NEW)+1] == choice.NEW+b"\0"
            b[pos] = ord("x")
            source = root/"original"
            source.write_bytes(b)
            choice.observe(selected,source,choice.ORIGINAL,held)
            for tool in (selected,broader):
                out = root/"edited"
                out.write_bytes(b"prior destination")
                q = sp.run([tool,"--print-soname","--set-soname",choice.NEW,"--output",out,source],
                           env=choice.ENV,capture_output=True)
                if held == 42:
                    ok = spoiled == 91
                else:
                    ok = tool == selected or spoiled == 298
                assert (q.returncode,q.stdout) == (int(not ok),choice.ORIGINAL+b"\n"), q
                if not ok:
                    assert out.read_bytes() == b"prior destination"
                    continue
                raw = out.read_bytes()
                _,dyn = sections(raw)[b".dynamic"]
                indices = [i for k,i in struct.iter_unpack("<QQ",raw[dyn[4]:dyn[4]+dyn[5]]) if k == 14]
                assert indices == [319,298 if spoiled == 91 else 91]
                choice.observe(tool,out,choice.NEW,held)
                assert sp.check_output([tool,"--print-rpath",out],env=choice.ENV) == sp.check_output(
                    [tool,"--print-rpath",source],env=choice.ENV)
                repeat = root/"again"
                sp.run([tool,"--set-soname",choice.NEW,"--output",repeat,out],env=choice.ENV,check=True)
                assert repeat.read_bytes() == raw

if __name__ == "__main__":
    with TemporaryDirectory(prefix="elf-occupied-soname-") as scratch:
        roles(Path(scratch),*(Path(x).resolve() for x in sys.argv[1:]))
