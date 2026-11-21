"""Run on a little-endian ELF64 Linux host with glibc and a system C compiler."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import platform
import struct
import subprocess

def interp(image):
    assert image[:6] == b"\x7fELF\x02\x01"
    start = struct.unpack_from("<Q", image, 32)[0]
    stride, count = struct.unpack_from("<HH", image, 54)
    for off in range(start, start + stride * count, stride):
        kind, _, pos, va, _, size, _, _ = struct.unpack_from("<II6Q", image, off)
        if kind == 3:
            return off, pos, va, size
    raise ValueError("PT_INTERP missing")

def named_interp(image):
    start = struct.unpack_from("<Q", image, 40)[0]
    stride, count, names = struct.unpack_from("<HHH", image, 58)
    names_pos = struct.unpack_from("<Q", image, start + stride * names + 24)[0]
    for header in range(start, start + stride * count, stride):
        name = names_pos + struct.unpack_from("<I", image, header)[0]
        if image[name:].split(b"\0", 1)[0] == b".interp":
            pos, size = struct.unpack_from("<QQ", image, header + 24)
            return header, image[pos:pos+size]
    raise ValueError(".interp missing")

def main():
    here = Path(__file__).resolve().parent
    with TemporaryDirectory(prefix="patchelf-loader-name-") as temp:
        work = Path(temp)
        def build(name, *options):
            file = work / name
            subprocess.run(["cc", here/"lookup.c", "-o", file, *options, "-ldl"], check=True)
            return file.read_bytes()

        probe = build("default")
        _, pos, _, size = interp(probe)
        loader = Path(probe[pos:pos + size - 1].decode()).resolve(strict=True)
        a, b = work/"loader-A", work/"loader-B"
        source = build("original", "-Wl,--dynamic-linker=" + str(a))
        header, pos, va, size = interp(source)
        a_bytes, b_bytes = (str(p).encode() + b"\0" for p in (a, b))
        section, section_bytes = named_interp(source)
        assert section_bytes == source[pos:pos+size] == a_bytes and len(a_bytes) == len(b_bytes)
        results = {}
        for name in ("both-B", "offset-B-address-A"):
            image = bytearray(source)
            if name == "both-B":
                image[pos:pos+size] = b_bytes
            else:
                struct.pack_into("<Q", image, header + 8, len(image))
                struct.pack_into("<Q", image, section + 24, len(image))
                image.extend(b_bytes)
            _, kernel_pos, target_va, target_size = interp(image)
            assert named_interp(image)[1] == image[kernel_pos:kernel_pos+target_size] == b_bytes
            assert target_va == va
            file = work/name
            file.write_bytes(image)
            file.chmod(0o755)
            assert not a.exists() and not b.exists()
            b.symlink_to(loader)
            run = subprocess.run([file, a, b], text=True, capture_output=True, check=True)
            results[name] = run.stdout.splitlines()
            assert not b.exists()
        assert results == {"both-B":["absent","loaded"],"offset-B-address-A":["loaded","absent"]}
        print(json.dumps(dict(machine=platform.machine(),glibc=platform.libc_ver(),
                              loader=str(loader),lookupOrder=["A","B"],results=results),indent=2))

if __name__ == "__main__":
    main()
