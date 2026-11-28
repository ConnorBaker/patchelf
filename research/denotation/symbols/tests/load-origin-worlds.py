"""Replay the full-extent DYNAMIC read against the compact AArch64 upstream package.

Arguments: candidate patchelf, compact all-map requester, matching provider.
Run on a 4 KiB AArch64 Linux host. All ELF variants are private temporary files.
"""
import os
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

tool, requester, provider = map(lambda arg: Path(arg).resolve(), sys.argv[1:])
ph = struct.Struct("<IIQQQQQQ")
original = requester.read_bytes()
assert os.sysconf("SC_PAGE_SIZE") == 4096
assert ph.unpack_from(original, 64+3*ph.size)[2:4] == (0x2bf08,0x3bf08)
assert ph.unpack_from(original, 64+4*ph.size)[2:7] == (0x2bf18,0x3bf18,0x3bf18,512,512)
assert ph.unpack_from(original, 64+7*ph.size)[0] == 0x6474e551
assert next(i for i in range(32) if struct.unpack_from("<Q",original,0x2bf18+16*i)[0] == 0) == 27

with TemporaryDirectory(prefix="elf-symbol-origins-") as tmp:
    w = Path(tmp)
    (w/"original").mkdir()
    (w/"after").mkdir()
    (w/"map").write_text("f1_special_suffix f1\n")
    (w/"original/libmany-syms.so").write_bytes(provider.read_bytes())

    def run(file, libraries):
        for eager in (False,True):
            env = {k:v for k,v in os.environ.items() if k not in ("LD_PRELOAD","LD_BIND_NOW","LD_AUDIT")}
            env["LD_LIBRARY_PATH"] = str(libraries)
            if eager:
                env["LD_BIND_NOW"] = "1"
            subprocess.run([file],env=env,check=True)

    def edit(source, result):
        return subprocess.run([tool,"--rename-dynamic-symbols",w/"map","--output",result,source],
                              capture_output=True)

    edit_provider = edit(provider,w/"after/libmany-syms.so")
    assert edit_provider.returncode == 0, edit_provider.stderr
    for label in ("same","different","through-stop","through-extent"):
        data = bytearray(original)
        if label in ("same","different"):
            # Both files supply the same initial GOT bytes on the host. Only
            # p_offset differs. On larger pages this later LOAD covers DYNAMIC.
            data[0x3f000:0x40000] = original[0x2f000:0x30000]
            off = 0x2f000 if label == "same" else 0x3f000
            ph.pack_into(data,64+7*ph.size,1,6,off,0x3f000,0x3f000,4096,4096,65536)
        else:
            width = 28*16 if label == "through-stop" else 512
            struct.pack_into("<Q",data,64+3*ph.size+32,16+width)
        src, out = w/label, w/(label+".out")
        src.write_bytes(data)
        src.chmod(0o755)
        run(src,w/"original")
        changed = edit(src,out)
        ok = changed.returncode == 0
        assert ok == (label in ("same","through-extent")), (label, changed.stderr)
        if ok:
            run(out,w/"after")
        else:
            assert not out.exists()
        print(f"{label}: original lazy/eager PASS, rename {changed.returncode}, file {out.exists()}")
    assert sum(a != b for a,b in zip((w/"same").read_bytes(),(w/"different").read_bytes())) == 1
