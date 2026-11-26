"""Check SONAME and NEEDED stdout ordering, argv resolution and publication independently."""
from pathlib import Path
from tempfile import TemporaryDirectory
import struct
import subprocess
import sys

from soname import COMMAND, ENV, OLD, READERS, package, run, sonames, upstream


def verify(tool, root, client):
    raw = bytearray(client.read_bytes())
    fields, *_, start, pool = READERS["roots"](raw, *READERS["rows"](raw))
    old, = [value for tag,value,_ in fields if tag == 1]
    at = fields[-1][2]+8
    assert raw[at:at+48] == bytes(48)
    which = pool.index(b"call\0")
    struct.pack_into("<QQ",raw,at,14,which)
    source, output, arg = (root/n for n in ("phases.so","out.so","spelling"))
    assert sonames(client) == []
    assert run(tool,"--print-soname","--set-soname","","--output",output,client).stdout == b""
    assert sonames(output) == [b""] and run(tool,"--print-soname",output).stdout == b""
    source.write_bytes(raw)
    # Resolve the last setter through @file and print the original name before NEEDED.
    arg.write_bytes(OLD)
    opts = ["--set-soname","discarded","--set-soname","@"+str(arg)]
    for flags in (["--print-needed",*opts,"--print-soname"],["--print-soname",*opts,"--print-needed"]):
        assert run(tool,*flags,"--output",output,source).stdout == b"call\n"+OLD+b"\n"
        assert run(tool,"--print-soname","--print-needed",output).stdout == OLD+b"\n"+OLD+b"\n"
        assert source.read_bytes() == raw
    # The new SONAME names the same library as the original NEEDED. Subsequent dependency
    # edits retain the elected alias, while the earlier NEEDED printer sees the original list.
    for later, final in [(["--remove-needed",OLD],b""),(["--replace-needed",OLD,"call"],b"call\n"),
                         (["--add-needed","call"],b"call\n"+OLD+b"\n")]:
        assert run(tool,*later,"--print-needed","--set-soname",OLD,"--output",output,source).stdout == OLD+b"\n"
        assert run(tool,"--print-soname","--print-needed",output).stdout == OLD+b"\n"+final
    # A non-UTF-8 spelling retains all its bytes across argv, @file, publication and stdout.
    raw[start+old] = 255
    source.write_bytes(raw)
    arg.write_bytes(b"\xff"+OLD[1:])
    run(tool,"--set-soname","@"+str(arg),"--output",output,source)
    assert run(tool,"--print-soname",output).stdout == arg.read_bytes()+b"\n"

    def refused(args, expected):
        output.write_bytes(b"prior publication")
        status = subprocess.run([tool,*args,"--output",output,source],env=ENV,capture_output=True)
        assert status.returncode and status.stdout == expected and output.read_bytes() == b"prior publication"

    refused(["--print-soname","--set-soname","@"+str(root/"missing")],b"")
    # First bad SONAME, later valid SONAME. Every offset is visited before either printer emits.
    struct.pack_into("<QQQQ",raw,at,14,len(pool),14,which)
    source.write_bytes(raw)
    refused(["--print-needed","--print-soname"],b"")
    refused(["--print-needed","--set-soname","call"],b"")
    # First valid SONAME followed by an invalid second NEEDED. Its earlier lines are visible.
    struct.pack_into("<QQQQ",raw,at,14,which,1,len(pool))
    source.write_bytes(raw)
    refused(["--print-needed","--print-soname"],b"call\n"+arg.read_bytes()+b"\n")
    # ET_EXEC short-circuits SONAME even without .dynstr or .dynamic.
    run("cc","-no-pie","-nostdlib","-Wl,-e,main","-x","c","-","-o",source,input=b"int main(void){return 0;}")
    executable = source.read_bytes()
    assert struct.unpack_from("<H",executable,16)[0] == 2
    assert run(tool,"--print-soname","--set-soname","unused","--output",output,source).stdout == b""
    assert source.read_bytes() == output.read_bytes() == executable
    no_programs = bytearray(executable)
    no_programs[32:40], no_programs[56:58] = bytes(8), bytes(2)
    source.write_bytes(no_programs)
    assert run(tool,"--print-soname","--set-soname","unused","--output",output,source).stdout == b""
    assert output.read_bytes() == no_programs
    for offset, width, value in [(60, 2, 0), (32, 8, len(executable))]:
        bad = bytearray(executable)
        bad[offset:offset+width] = value.to_bytes(width,"little")
        source.write_bytes(bad)
        refused(["--print-soname"],b"")


if __name__ == "__main__":
    with TemporaryDirectory(prefix="elf-soname-phase-") as tmp:
        root = Path(tmp)
        clients, _ = package(root)
        for tool in (map(Path,sys.argv[1:]) if sys.argv[1:] else (upstream(root), COMMAND)):
            verify(tool.resolve(),root,clients[OLD])
        print("SONAME and NEEDED phase, raw argv, failure and ET_EXEC controls passed.")
