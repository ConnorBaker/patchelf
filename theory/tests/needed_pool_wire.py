"""Require a new spelling and a new operand on the same linked DSO; run after lake build."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from needed_wire import ENV, MID, OLD, THEORY, fixture, live, run, tags, watch_coordinate


def check(work):
    root,source,_,before,old,_,later = fixture(work,"A")
    desired = b"libfresh.so"
    assert desired not in before
    provider = root/desired.decode()
    run("cc","-shared","-fPIC","-nostdlib","-Wl,-soname,"+provider.name,"-x","c","-","-o",provider,
        input=b"int answer(void) { return 79; }")
    keep = watch_coordinate(source)
    pos = later+256
    width = len(desired)+1
    assert before[pos:pos+width]==bytes(width) and pos%256==old%256
    orig = source.read_bytes()
    pool_base = orig.index(before)
    outputs = []
    cases = [(pos-2,width+4,[keep],True), (pos-2,width+4,[],True),
             (pos-2,width+4,[pool_base+pos],True),
             (pos-2,width+4,[keep,pool_base+pos],False), (pos+1,width,[keep],False),
             (pos,0,[keep],False)]
    for start,length,held,allowed in cases:
        out = root/"edited.so"
        out.write_bytes(b"unmodified destination")
        cmd = subprocess.run(["lake","env","lean","--run","tests/Needed.lean",source,out,
                              OLD.decode(),desired.decode(),str(start),str(length),*map(str,held)],
                             cwd=THEORY,env=ENV,capture_output=True)
        assert cmd.returncode==int(not allowed) and not cmd.stderr and not cmd.stdout, (cmd.returncode,cmd.stdout,cmd.stderr)
        assert source.read_bytes()==orig
        if not allowed:
            assert out.read_bytes()==b"unmodified destination"
            continue
        after=out.read_bytes()
        observed_pool=after[pool_base:pool_base+len(before)]
        chosen = int.from_bytes(after[keep:keep+8],"little")
        assert start <= chosen <= start+length-len(desired)
        assert observed_pool == before[:chosen]+desired+b'\0'+before[chosen+width:]
        assert before[old:].split(b'\0',1)[0]==observed_pool[old:].split(b'\0',1)[0]==OLD
        if pool_base+pos in held:
            assert chosen>pos and after[pool_base+pos]==0
        if keep in held:
            assert chosen==pos and chosen!=start and live(out)==(79,old%256)
        assert tags(out)==([desired,MID,desired],tags(source)[1]) and live(out)==(79,chosen%256)
        outputs.append((start,length,held,chosen,live(out)))
    print("New spelling and moved DT_NEEDED reference, preserved original spelling and watched byte:",outputs)


if __name__=="__main__":
    with TemporaryDirectory(prefix="elf-needed-pool-window-") as tmp:
        check(Path(tmp))
