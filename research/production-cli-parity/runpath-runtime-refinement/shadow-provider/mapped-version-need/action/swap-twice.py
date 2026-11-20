"""Compare two applications of one involutive name swap on original and duplicated strings."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess

p = argparse.ArgumentParser()
for name in ("occurrences", "editor", "qemu", "sysroot", "work", "lake", "project"):
    p.add_argument("--" + name, type=Path, required=True)
a = p.parse_args()
a.work.mkdir()
(a.work / "a").symlink_to((a.occurrences / "a").resolve())
proof = Path(__file__).with_name("SwapRead.lean").resolve()
swaps = ["--replace-needed", "libchoice.so", "other.so", "--replace-needed", "other.so", "libchoice.so"]
records = {}
for kind in ("cycle-absent", "cycle-count-one"):
    for layout in ("original", "duplicate", "missing-backing"):
        data = bytearray((a.occurrences / kind).read_bytes())
        if layout != "original":
            # Both pools now contain another encoding of libchoice.so at index 80.
            sh = struct.unpack_from("<I",data,32)[0]
            struct.pack_into("<I",data,sh+40+20,96)
            if layout == "duplicate":
                struct.pack_into("<II",data,52+3*32+16,96,96)
            for dyn in (0x3f54,0x6f54):
                for cell in range(dyn,dyn+160,8):
                    tag, _ = struct.unpack_from("<II",data,cell)
                    if tag == 0:
                        break
                    if tag == 10:
                        struct.pack_into("<I",data,cell+4,96)
                struct.pack_into("<I",data,dyn+4,80)
            for start in (0x1000,0x5000):
                data[start+80:start+93] = b"libchoice.so\0"
        src = a.work / (kind+"-"+layout)
        src.write_bytes(data)
        src.chmod(0o755)
        files = [src]
        record = {"runs":[]}
        records[src.name] = record
        for i in range(3):
            if i:
                out = src.with_suffix("."+str(i))
                out.write_bytes(b"sentinel")
                out.chmod(0o755)
                result = subprocess.run([a.editor,*swaps,"--output",out,files[-1]],capture_output=True)
                if result.returncode:
                    assert out.read_bytes() == b"sentinel"
                    record["refusal"] = result.stderr.decode().strip()
                    break
                files.append(out)
            active = files[-1]
            buf = active.read_bytes()
            guest = subprocess.run([a.qemu,"-L",a.sysroot,active],capture_output=True)
            record["runs"].append(dict(sha256=hashlib.sha256(buf).hexdigest(),guest=guest.returncode,
                                       indices=[struct.unpack_from("<I",buf,k)[0] for k in (0x3f58,0x6f58)]))
        if len(files) == 3:
            run = subprocess.run([a.lake,"env","lean","--run",proof,*[f.resolve() for f in files]],
                                 cwd=a.project,capture_output=True,text=True,check=True)
            checks = run.stdout.splitlines()
            assert checks == ["true","true","true"], checks
            record["each_step_and_roundtrip_meaning"] = checks
            record["exact_original_bytes"] = files[-1].read_bytes() == data
        assert src.read_bytes() == data
print(json.dumps(dict(editor=hashlib.sha256(a.editor.read_bytes()).hexdigest(),cases=records),indent=2))
