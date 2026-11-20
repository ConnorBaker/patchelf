"""Reproduce the PPC64 dynamic-hash and loader frontier on pinned upstream fixtures."""
import argparse
import hashlib
import json
from pathlib import Path
import resource
import struct
import subprocess
import tempfile

sha = lambda bs: hashlib.sha256(bs).hexdigest()


def write_word(data, at, value):
    struct.pack_into(">Q", data, at, value)


def fixtures(base):
    guest = bytearray((base / "main").read_bytes())
    dso = bytearray((base / "libtest.so").read_bytes())
    assert sha(guest) == "306b413d09dbdc99e2b86e1d6b0f0b0e5492a3a762a2b90739cc1b77c66eef74"
    assert sha(dso) == "20063b172b0f2aec3c02a49e5d9e8b0e65ad28524f74b33ce0d423dc0b64b452"
    # Move the runtime hash into old padding after a shortened, correctly terminated pool.
    end = 0x288
    dso[end-1] = 0
    write_word(dso, 0x10130+4*64+32, end-0x200)
    write_word(dso, 0xfe00+5*16+8, end-0x200)
    dso[end:end+0x24] = dso[0x1a8:0x1a8+0x24]
    write_word(dso, 0xfe00+2*16+8, end)
    # Actual ELFv2 process entry invokes exit(42). Require one strong test relocation before entry.
    guest[0x380:0x38c] = bytes.fromhex("380000013860002a44000002")
    guest[0x310:0x315] = b"test\0"
    guest[0x318:0x330] = bytes(24)
    guest[0x330:0x348] = struct.pack(">IBBHQQ", 0x310-0x2b8, 0x12, 0, 0, 0, 0)
    guest[0x350:0x368] = struct.pack(">QQq", 0x1ff00, 1 << 32 | 38, 0)
    write_word(guest, 0xfde0+5*16+8, 0x318)
    for i, (tag, value) in enumerate(((7, 0x350), (8, 24), (9, 24), (0, 0))):
        struct.pack_into(">QQ", guest, 0xfde0+(12+i)*16, tag, value)
    return guest, dso


def actual_hash(data):
    start = struct.unpack_from(">Q", data, 32)[0]
    stride, count = struct.unpack_from(">HH", data, 54)
    ph = [struct.unpack_from(">IIQQQQQQ", data, start+i*stride) for i in range(count)]
    dyn, = [p for p in ph if p[0] == 2]
    tags = {}
    for i in range(dyn[2], dyn[2]+dyn[5], 16):
        tag, val = struct.unpack_from(">QQ", data, i)
        if tag == 0:
            break
        tags[tag] = val
    ptr = tags[0x6ffffef5]
    load, = [p for p in ph if p[0] == 1 and p[3] <= ptr and ptr+16 <= p[3]+p[5]]
    pos = load[2]+ptr-load[3]
    return {"dt_gnu_hash":ptr,"offset":pos,"header":struct.unpack_from(">4I", data, pos)}


def run_loader(qemu, loader, provider, consumer):
    proc = subprocess.run([qemu, loader, "--library-path", provider, consumer], capture_output=True, timeout=6,
                          preexec_fn=lambda:resource.setrlimit(resource.RLIMIT_CORE, (0, 0)))
    return proc.returncode


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    for k in ("fixtures","candidate","upstream","qemu","loader","out"):
        arg.add_argument("--"+k, required=True, type=Path)
    arg.add_argument("--expect", choices=("rejected","refusal","success"), required=True)
    a=arg.parse_args()
    a.out.mkdir(exist_ok=True, parents=True)
    stage=Path(tempfile.mkdtemp(dir=a.out.resolve()))
    for name in ("source","candidate","upstream","missing"):
        (stage/name).mkdir()
    guest, dso=fixtures(a.fixtures)
    consumer=stage/"consumer";consumer.write_bytes(guest)
    src=stage/"source/libtest.so";src.write_bytes(dso)
    world=lambda name:run_loader(a.qemu, a.loader, stage/name, consumer)
    assert world("source")==42 and world("missing")==127
    result={"guest":sha(guest),"provider":sha(dso),"source_hash":actual_hash(dso),"source_exit":42,
            "missing_exit":127,"qemu":sha(a.qemu.read_bytes()),"loader":sha(a.loader.read_bytes()),"runs":{}}
    for key, exe in (("candidate",a.candidate),("upstream",a.upstream)):
        out=stage/key/"libtest.so"
        out.write_bytes(b"destination sentinel")
        proc=subprocess.run([exe,"--add-rpath","x","--output",out,src],capture_output=True,timeout=10)
        data=out.read_bytes()
        assert src.read_bytes()==dso
        row={"executable":sha(exe.read_bytes()),"status":proc.returncode}
        mode=a.expect if key=="candidate" else "success"
        if mode=="refusal":
            assert proc.returncode and data==b"destination sentinel"
            row.update(diagnostic=proc.stderr.decode().strip(),sentinel_retained=True)
        else:
            assert proc.returncode==0
            raw=actual_hash(data)
            status=world(key)
            assert raw["header"][0]==(0x78000002 if mode=="rejected" else 2)
            assert status==(-11 if mode=="rejected" else 42),status
            row.update(output=sha(data),runtime_hash=raw,guest_status=status)
        result["runs"][key]=row
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    main()
