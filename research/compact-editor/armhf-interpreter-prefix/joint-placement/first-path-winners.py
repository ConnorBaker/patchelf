"""Test compatible pool overlaps and compare the initial debugger word on the official AMD64 file."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import socket
import struct
import subprocess
from tempfile import TemporaryDirectory
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
table = runpy.run_path(str(HERE / "symbol-relocations.py"))["table"]
REQUEST = b"/foo:/bar:/xxxxxxxxxxxxxxx\0"


def intervals(src):
    data, width, endian, _, _, _, sections = table(src)
    header = struct.unpack_from(endian + ("HHIIIIIHHHHHH" if width == 4 else "HHIQQQIHHHHHH"), data, 16)
    phoff, (phent, phnum) = header[4], header[8:10]
    held = bytearray(len(data))
    def retain(pos, size):
        assert pos + size <= len(data)
        held[pos:pos+size] = bytes([1]) * size
    retain(0, header[7])
    retain(phoff, phent * phnum)
    loads = []
    for i in range(phnum):
        p = struct.unpack_from(endian + ("8I" if width == 4 else "II6Q"), data, phoff+i*phent)
        pos, size, flags = (p[1], p[4], p[6]) if width == 4 else (p[2], p[5], p[1])
        if p[0] == 1 and flags & 4:
            loads.append((pos, size))
        elif p[0] not in (0, 1, 2, 0x6474e552):
            retain(pos, size)
    for name, (_, s) in sections.items():
        if name not in (".dynamic", ".dynstr") and s[1] != 8:
            retain(s[4], s[5])
    dyn, pool = [sections[k][1] for k in (".dynamic", ".dynstr")]
    payload = data[pool[4]:pool[4]+pool[5]] + REQUEST
    positions = {i for start, n in loads for i in range(start, start+n-len(payload)+1)}
    agreeing = [i for i in positions if all(not held[i+k] or data[i+k] == v for k, v in enumerate(payload))]
    order = "little" if endian == "<" else "big"
    rows = [int.from_bytes(data[i:i+width], order) for i in range(dyn[4], dyn[4]+dyn[5], 2*width)]
    live = rows[:rows.index(0)]
    assert 29 not in live and len(rows) >= len(live)+2
    matches = []
    for n in range(len(live)+1):
        tags = live[:n] + [29] + live[n:] + [0]
        ends = dyn[4] + len(tags)*2*width
        words = {dyn[4]+2*width*j+k: v for j, tag in enumerate(tags)
                 for k, v in enumerate(tag.to_bytes(width, order))}
        for start in agreeing:
            if all(words.get(i, v) == v for i, v in enumerate(payload, start)):
                matches.append(start)
                assert start < ends and dyn[4] < start+len(payload), (src, start, ends)
    if src.name == "no-rpath-ia64":
        assert len(matches) == 52 and set(matches) == {0xd47, 0xd48}
        assert ends == 0xd50 and dyn[4]+dyn[5] == 0xd90
    else:
        assert not matches, (src, matches)
    return len(positions), len(agreeing), len(matches)


def debugger_slot(src):
    data, width, endian, _, _, _, sections = table(src)
    _, dyn = sections[".dynamic"]
    for i in range(0, dyn[5], 2*width):
        tag, _ = struct.unpack_from(endian+"QQ", data, dyn[4]+i)
        if tag == 21:
            return dyn[3]+i+width
    raise ValueError("missing DT_DEBUG")


def debug_at_entry(qemu, root, src, addresses):
    def packet(sock, command):
        data = command.encode()
        sock.sendall(b"$"+data+b"#"+b"%02x"%(sum(data)%256))
        while (lead := sock.recv(1)) != b"$":
            if not lead:
                raise EOFError("QEMU closed debugger connection")
        data = bytearray()
        while (x := sock.recv(1)) != b"#":
            if not x:
                raise EOFError("QEMU closed debugger connection")
            data.extend(x)
        sock.recv(2)
        sock.sendall(b"+")
        return data.decode()
    with socket.socket() as free:
        free.bind(("127.0.0.1", 0))
        port = free.getsockname()[1]
    proc = subprocess.Popen([qemu, "-L", root, "-g", str(port), src], stdout=subprocess.DEVNULL)
    try:
        for _ in range(100):
            try:
                sock = socket.create_connection(("127.0.0.1", port), .1)
                break
            except OSError:
                time.sleep(.02)
        else:
            raise RuntimeError("guest debugger did not start")
        with sock:
            sock.settimeout(8)
            assert packet(sock, "?").startswith("T")
            header = src.read_bytes()[:64]
            order = "little" if header[5] == 1 else "big"
            width = 4 if header[4] == 1 else 8
            entry = int.from_bytes(header[24:24+width],order)
            trap = 4 if int.from_bytes(header[18:20],order) == 8 else 1
            assert packet(sock, f"Z0,{entry:x},{trap}") == "OK" and packet(sock,"c").startswith("T05")
            return [int.from_bytes(bytes.fromhex(packet(sock,f"m{va:x},{width}")),order) for va in addresses]
    finally:
        proc.terminate()
        proc.wait(timeout=3)


def debug_case(selected, broader, qemu, guest):
    src = ROOT/"tests/no-rpath-prebuild/no-rpath-amd64"
    with TemporaryDirectory() as tmp:
        selected_out, broader_out = (Path(tmp)/n for n in ("selected", "broader"))
        for cmd, out in [(selected, selected_out), (broader, broader_out)]:
            subprocess.run([cmd, "--set-rpath", "libc.so.6", "--output", out, src], check=True)
            assert subprocess.check_output([cmd, "--print-rpath", out]) == b"libc.so.6\n"
        before, after = debugger_slot(src), debugger_slot(broader_out)
        assert before == debugger_slot(selected_out) and after == before+16
        for file in [src, selected_out, broader_out]:
            x, y = debug_at_entry(qemu, guest, file, [before, after])
            assert (x == 24 and y > 0x10000) if file == broader_out else x > 0x10000
            print(file.name, hex(before), hex(x), hex(after), hex(y))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--debug", nargs=4, metavar=("SELECTED", "BROADER", "QEMU_X86_64", "AMD64_ROOT"))
    args = cli.parse_args()
    cases = json.loads((ROOT/"editor/tests/upstream-suite.json").read_text())["official_prebuilt_sources"]["cases"]
    for name, case in sorted(cases.items()):
        src = ROOT/"tests/no-rpath-prebuild"/name
        assert hashlib.sha256(src.read_bytes()).hexdigest() == case["source_sha256"]
        print(name, *intervals(src))
    if args.debug:
        debug_case(*(Path(p).resolve() for p in args.debug))
