"""Read one NEEDED operand through both the loader and upstream's named sections."""
import argparse
import struct
import sys
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from needed_version import upstream
from table_extent import COMMAND, ENV, OLD, READERS, calls, fixture, link, run, views


def print_checks(root, control, different, reference):
    """Stdout comes from the original named table, even when a later action fails."""
    output = root/"printed.so"
    for source in (control,different):
        original = source.read_bytes()
        expected = run(reference,"--print-needed",source).stdout
        assert expected == (b"red" if source == different else OLD)+b"\n"
        assert run(COMMAND,"--print-needed",source).stdout == expected and source.read_bytes() == original
        assert run(COMMAND,"--print-needed","--output",output,source).stdout == expected
        assert output.read_bytes() == original
        args = ["--replace-needed",OLD,b"box","--output",output]
        quiet = subprocess.run([COMMAND,*args,source],capture_output=True,env=ENV)
        result = output.read_bytes()
        for flags in (["--print-needed",*args],[*args,"--print-needed"]):
            output.write_bytes(original)
            proc = subprocess.run([COMMAND,*flags,source],capture_output=True,env=ENV)
            assert proc.stdout == expected and proc.returncode == quiet.returncode
            assert output.read_bytes() == result and source.read_bytes() == original

    raw = bytearray((root/"two.so").read_bytes())
    fields, _, _, _, start, pool = READERS["roots"](raw,*READERS["rows"](raw))
    first,second,*_ = [(i,at) for tag,i,at in fields if tag == 1]
    raw[start+first[0]] = 255
    struct.pack_into("<Q",raw,second[1],len(pool))
    malformed = root/"partial.so"
    malformed.write_bytes(raw)
    for exe in (reference,COMMAND):
        output.write_bytes(b"prior publication")
        proc = subprocess.run([exe,"--print-needed","--replace-needed",OLD,"box","--output",output,malformed],
                              capture_output=True,env=ENV)
        assert proc.returncode == 1 and proc.stdout == bytes([255])+OLD[1:]+b"\n"
        assert output.read_bytes() == b"prior publication"


def split_fixture(work):
    root, *_ = fixture(work,"A")
    (root/"box").write_bytes((root/"libnew.so").read_bytes())
    src, control, split = [root/name for name in ("x.so","control.so","split.so")]
    pool = root/"strings"
    pool.write_bytes(views(link(root,True,"x"))[1]+b"red\0")
    run("objcopy","--add-section",f".shadow={pool}",src,control)
    raw = bytearray(control.read_bytes())
    _, ss = READERS["rows"](raw)
    names = ss[struct.unpack_from("<H",raw,62)[0]][1][4]
    byname = {bytes(READERS["spelling"](raw,names+s[0])):(i,s[0]) for i,s in ss}
    at = names+byname[b".dynsym"][1]
    raw[at:at+7] = b".lookup"  # The symbol table has a different name and retains its original sh_link.
    control.write_bytes(raw)
    real, realname = byname[b".dynstr"]
    shadow, shadowname = byname[b".shadow"]
    struct.pack_into("<I",raw,real,shadowname)
    struct.pack_into("<II",raw,shadow,realname,3)  # Name the non-ALLOC table .dynstr and give it SHT_STRTAB.
    split.write_bytes(raw)
    pos, bound = struct.unpack_from("<QQ",raw,shadow+24)
    _, active, old_index, _, _ = views(split)
    resident, different = root/"resident.so", root/"different.so"
    def at(index, name):
        result = bytearray(raw)
        result[pos+index:pos+index+len(name)+1] = name+bytes(1)
        return result
    assert bound == len(active)+4
    resident.write_bytes(at(len(active),b"box"))
    different.write_bytes(at(old_index,b"red"))
    # Reverse which tool sees the independent spelling. In this file only the
    # section link selects red. Pinned patchelf and the running loader see OLD.
    linked_only = root/"linked-only.so"
    linked = bytearray(control.read_bytes())
    linked[pos+old_index:pos+old_index+4] = b"red\0"
    struct.pack_into("<I",linked,shadow+4,3)
    struct.pack_into("<I",linked,byname[b".dynamic"][0]+40,
                     next(i for i,(at,_) in enumerate(ss) if at == shadow))
    linked_only.write_bytes(linked)
    return control, split, resident, different, linked_only


def check(work, baseline, reference):
    control, split, resident, different, linked_only = split_fixture(work)
    root = control.parent
    out = root / "out.so"
    print_checks(root,control,different,reference)
    for source, named, by_link in [(different,b"red",OLD),(linked_only,OLD,b"red")]:
        assert calls(source,"x",True) == (31,46,7)
        for names, allowed, kept in [([b"absent"], True, True), ([OLD], False, True),
                                     ([b"red"], False, True), ([b"red", OLD], True, False)]:
            args = [arg for name in names for arg in ("--remove-needed", name)]
            out.write_bytes(b"prior publication")
            result = subprocess.run([COMMAND,"--print-needed",*args,"--output",out,source],env=ENV,capture_output=True)
            assert result.stdout == named+b"\n" and (result.returncode == 0) == allowed, (source,names,result.stderr)
            if not allowed:
                assert out.read_bytes() == b"prior publication"
                continue
            assert run(reference,"--print-needed",out).stdout == (named+b"\n" if kept else b"")
            raw_out = out.read_bytes()
            ps_out,ss_out = READERS["rows"](raw_out)
            fields, _, _, _, _, runtime_pool = READERS["roots"](raw_out,ps_out,ss_out)
            dynamic, = [section for _,section in ss_out if section[1] == 6]
            strings = ss_out[dynamic[6]][1]
            linked_pool = raw_out[strings[4]:strings[4]+strings[5]]
            for table, spelling in [(runtime_pool,OLD),(linked_pool,by_link)]:
                assert [READERS["spelling"](table,i) for t,i,_ in fields if t == 1] == ([spelling] if kept else [])
            if kept:
                assert raw_out == source.read_bytes()
            else:
                probe = [sys.executable,"-c",
                         "import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).call())",out]
                missing = subprocess.run(probe,env=ENV,capture_output=True)
                assert missing.returncode and b"undefined symbol: answer" in missing.stderr
                provided = subprocess.run(probe,env=ENV | {"LD_PRELOAD":str(root/OLD.decode())},
                                          check=True,capture_output=True)
                assert provided.stdout == b"31\n"
    def observe(file):
        _, strings, index, _, _ = views(file)
        return READERS["spelling"](strings,index), run(reference,"--print-needed",file).stdout.strip(), calls(file,"x",True)
    for source in (control,split,resident,different):
        before = b"red" if source == different else OLD
        assert observe(source) == (OLD,before,(31,46,7))
        for exe, earlier in [(baseline,True),(COMMAND,False)]:
            if exe is None:
                continue
            out.write_bytes(b"prior publication")
            edit = subprocess.run([exe,"--replace-needed",OLD,"box","--output",out,source],capture_output=True,env=ENV)
            if source == split and not earlier and edit.returncode:
                assert edit.returncode == 1 and out.read_bytes() == b"prior publication"
            else:
                expected = b"red" if source == different or (source == split and earlier) else b"box"
                assert edit.returncode == 0 and observe(out) == (b"box",expected,(79,46,7)), edit.stderr


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--baseline",type=Path)
    args.add_argument("--upstream",type=Path)
    options = args.parse_args()
    with TemporaryDirectory() as directory:
        work = Path(directory)
        check(work,options.baseline,options.upstream or upstream(work))
