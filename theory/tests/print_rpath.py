"""Exercise named string-table selection, lookup order, and stdout phases on an ELF64 DSO."""
from pathlib import Path
from tempfile import TemporaryDirectory
import struct
import subprocess
import sys

from needed_version import upstream
from replacement_command import COMMAND
from table_extent import ENV, READERS, run


def verify(tool, root, original):
    data = original.read_bytes()
    _, sections = READERS["rows"](data)
    dynamic = next((header, row) for header, row in sections if row[1] == 6)
    strings = sections[dynamic[1][6]][1]
    start, size = strings[4:6]
    pool = data[start:start+size]
    a, b = [pool.index(name+b"\0") for name in (b"alpha", b"beta")]
    src, out = root/"rows.so", root/"out.so"

    def rows(cells):
        raw = bytearray(data)
        for n, cell in enumerate([*cells, (0, 0)]):
            struct.pack_into("<QQ", raw, dynamic[1][4]+16*n, *cell)
        src.write_bytes(raw)

    def check(args, stdout, status=0):
        out.write_bytes(b"previous publication")
        cp = subprocess.run([tool, *args, "--output", out, src], env=ENV, capture_output=True)
        assert (cp.returncode, cp.stdout) == (status, stdout), (tool, args, cp.stdout, cp.stderr)
        assert out.read_bytes() == (src.read_bytes() if status == 0 else b"previous publication")

    for cells, line in [
        ([], b"\n"), ([(15,a), (15,b)], b"beta\n"),
        ([(15,a), (29,b), (15,size)], b"beta\n"), ([(29,a), (15,size), (29,b)], b"beta\n"),
        ([(29,0), (15,b)], b"\n"),
    ]:
        rows(cells)
        check(["--print-rpath", "--print-rpath"], line)
    rows([(29,a)])
    raw = bytearray(src.read_bytes())
    raw[start+a] = 255
    src.write_bytes(raw)
    check(["--print-rpath"], b"\xfflpha\n")
    rows([(14,a), (1,b), (15,b), (29,a)])
    for order in [["--print-needed", "--print-rpath", "--print-soname"],
                  ["--print-rpath", "--print-soname", "--print-needed"]]:
        check(order, b"alpha\nalpha\nbeta\n")
    for invalid in [[(15,size), (29,a)], [(29,size), (29,a)], [(29,a), (1,size)]]:
        rows([(14,b), *invalid])
        check(["--print-needed", "--print-rpath", "--print-soname"], b"beta\n", 1)
    rows([(15,a)])
    check(["--print-rpath", "--force-rpath"], b"alpha\n")
    check(["--print-rpath", "--set-rpath", "alpha", "--add-rpath", "beta"], b"", 1)
    check(["--set-rpath", "@"+str(root/"missing-response"), "--print-rpath"], b"", 1)
    # An invalid SONAME setter runs before the valid path printer.
    rows([(15,a), (14,size)])
    check(["--print-rpath", "--set-soname", "alpha"], b"", 1)
    # A named NOBITS .dynamic skips the query completely. A pathless active section prints a newline.
    raw = bytearray(data)
    struct.pack_into("<I", raw, dynamic[0]+4, 8)
    src.write_bytes(raw)
    check(["--print-rpath"], b"")
    raw = bytearray(data)
    struct.pack_into("<I", raw, dynamic[0], strings[0])
    src.write_bytes(raw)
    check(["--print-rpath"], b"", 1)
    # The unknown argument is a second pathname. Its position decides whether the first reply escapes.
    rows([(29,b)])
    assert run(tool,"--print-rpath","--output","",src,src).stdout == b"beta\nbeta\n"
    missing = "--not-a-real-option"
    for files, lines in [([src,missing], b"beta\n"), ([missing,src], b"")]:
        cp = subprocess.run([tool, "--print-rpath", *files], cwd=root, env=ENV, capture_output=True)
        assert (cp.returncode, cp.stdout) == (1, lines)

    # Repeated requests supply one value. The last response file wins even for ADD.
    arg = root/"response"
    arg.write_bytes(b"beta")
    for flag in ("--set-rpath","--add-rpath"):
        status = run(tool,"--print-rpath",flag,"alpha",flag,"@"+str(arg),"--output",out,original)
        assert status.stdout == b"\n" and run(tool,"--print-rpath",out).stdout == b"beta\n"


def split_pool(tool, root, original):
    # Preserve the original dynamic tags and their LOAD mapping. Only the public
    # .dynstr name changes owners; the sh_link still selects the original bytes.
    raw = original.read_bytes()
    fields, *_, pool = READERS["roots"](raw, *READERS["rows"](raw))
    image = bytearray(raw)
    index = pool.index(b"alpha\0")
    struct.pack_into("<QQ",image,fields[-1][2]+8,29,index)
    base, shadow, split = (root/n for n in ("before.so","names","split.so"))
    base.write_bytes(image)
    shadow.write_bytes(pool.replace(b"alpha\0",b"gamma\0"))
    run("objcopy","--add-section",f".shadow={shadow}",base,split)
    data = bytearray(split.read_bytes())
    _, sections = READERS["rows"](data)
    names = sections[struct.unpack_from("<H",data,62)[0]][1][4]
    byname = {bytes(READERS["spelling"](data,names+s[0])): (at,s) for at,s in sections}
    real, moved = byname[b".dynstr"], byname[b".shadow"]
    struct.pack_into("<I",data,real[0],moved[1][0])
    struct.pack_into("<II",data,moved[0],real[1][0],3)
    split.write_bytes(data)
    assert run(tool,"--print-rpath",base).stdout == b"alpha\n"
    assert run(tool,"--print-rpath",split).stdout == b"gamma\n"


if __name__ == "__main__":
    with TemporaryDirectory(prefix="elf-print-path-") as temp:
        work = Path(temp)
        src = work/"linked.so"
        run("cc","-shared","-nostdlib","-fPIC","-Wl,--build-id=none,--spare-dynamic-tags=9",
            "-x","c","-","-o",src,input=b"int alpha(void){return 1;} int beta(void){return 2;}")
        for exe in ([Path(p) for p in sys.argv[1:]] if sys.argv[1:] else [upstream(work), COMMAND]):
            verify(exe.resolve(), work, src)
            split_pool(exe.resolve(), work, src)
        print("Named path election, superseded operands, NEEDED validation and print order passed.")
