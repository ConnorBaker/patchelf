"""Compare equal decoded names at different string-pool indices on AArch64 Linux."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import resource
import runpy
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
RESEARCH = next(p for p in HERE.parents if p.name == "research")
FIXTURES = RESEARCH / "production-cli-parity/path-version-needs/fitting-source-choice/mode-source/checked/debug-public/fixtures"
PINS = {
    "upstream": "48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261",
    "selected": "9d860196efbcd414150386a64208036e785db3cc9db26f16c30c239bc9de7981",
    "held": "b1b24e89d20fc2a3c58fb9c2e5e7c324007b43d9907cfbe90e30b7716a21fcc1",
}
PREFIX = b"$ORIGIN/providers:"
PROVIDER = b"libhiapi.so"
REQUEST = PREFIX + b"q" * (82 - len(PREFIX))
MIXED = next(p for p in HERE.parents if p.name == "mixed")
PROBE = """import ctypes as c, sys
d = c.CDLL(sys.argv[1])
class LinkMap(c.Structure):
    _fields_ = [('load_bias', c.c_ulong), ('name', c.c_char_p), ('ld', c.POINTER(c.c_ulong))]
link = c.POINTER(LinkMap)()
# RTLD_DI_LINKMAP, public glibc interface. Inspect the opened library's actual DYNAMIC.
assert c.CDLL(None).dlinfo(c.c_void_p(d._handle), 2, c.byref(link)) == 0
ld = link.contents.ld
tags = []
needed = []
for i in range(256):
    tag = ld[2*i]
    if tag == 0:
        break
    if tag == 1:
        needed.append(ld[2*i+1])
    if tag in (15, 29):
        tags.append(tag)
else:
    raise ValueError('missing DYNAMIC terminator')
print(d.answer(), d.second_need(), tags, needed)
"""
ALIAS_PROBE = """import ctypes,os,sys
d=ctypes.CDLL(sys.argv[1])
assert ctypes.CDLL(sys.argv[2], mode=os.RTLD_NOLOAD|os.RTLD_NOW)._handle == d._handle
"""


def digest(data):
    return hashlib.sha256(data).hexdigest()


def make_inputs(package):
    for family in ("matching-link", "canonical"):
        image = bytearray(gzip.decompress((FIXTURES / (family + ".so.gz")).read_bytes()))
        pool = 0xa00
        start = pool + 69
        end = image.index(0, start)
        assert end - start == 86 and image[pool+31:pool+42] == PROVIDER
        image[start:end] = PREFIX + b"z" * (end-start-len(PREFIX)-len(PROVIDER)) + PROVIDER
        suffix = end-len(PROVIDER)-pool
        for role, section, page in [
            ("separate", 31, 31), ("section-shared", suffix, 31),
            ("page-shared", 31, suffix), ("both-shared", suffix, suffix),
        ]:
            src = bytearray(image)
            for table, index in [(0x20000, section), (0x30000, page)]:
                assert struct.unpack_from("<QQ", src, table) == (1, 31)
                struct.pack_into("<Q", src, table+8, index)
            (package / f"{family}-{role}").write_bytes(src)


def program_inputs(work):
    generate = runpy.run_path(str(HERE.parent.parent / "replay.py"))["generate"]
    base = bytearray(generate(work).read_bytes())
    assert base[0x148:0x154] == b"libsample.so"
    base[0x148:0x154] = b"riginal/long"
    assert struct.unpack_from("<QQ", base, 0x198) == (14, 16)
    result = []
    for role, index in [("separate", 16), ("shared", 31)]:
        data = bytearray(base)
        struct.pack_into("<Q", data, 0x1a0, index)
        source = work / ("program-" + role)
        source.write_bytes(data)
        source.chmod(0o755)
        assert program_observations(source) == [0, 0]
        result.append(source)
    return result


def program_observations(path):
    path.chmod(0o755)
    native = subprocess.run([path], capture_output=True, timeout=5)
    alias = subprocess.run([sys.executable, "-IS", "-c", ALIAS_PROBE, path, "riginal/long"],
                           capture_output=True, timeout=5, env=clean_env())
    return [native.returncode, alias.returncode]


def clean_env():
    return {k: v for k, v in os.environ.items() if not k.startswith("LD_")}


def provider(directory, a, b):
    directory.mkdir()
    (directory / "p.c").write_text(f"int api(void) {{ return {a}; }}\nint anchor(void) {{ return {b}; }}\n")
    (directory / "v.map").write_text("VERS_1 { global: api; }; VERS_2 { global: anchor; local: *; } VERS_1;\n")
    subprocess.run(["cc", "-shared", "-fPIC", "-nostdlib", "p.c",
                    "-Wl,--build-id=none,-soname,libhiapi.so,--version-script=v.map",
                    "-o", "libhiapi.so"], cwd=directory, check=True)


def execution(path, alternate):
    env = clean_env()
    if alternate:
        env["LD_LIBRARY_PATH"] = str(alternate)
    p = subprocess.run([sys.executable, "-IS", "-c", PROBE, path], env=env,
                       capture_output=True, timeout=8)
    # Library extraction and path may vary. Preserve the glibc diagnostic line.
    return [p.returncode, p.stdout.decode().strip(), [s.replace(str(path.parent.parent), "<trial>") for s in p.stderr.decode().splitlines()[-1:]]]


def compare(work, editors, variants, lean):
    package = work / "build"
    package.mkdir()
    provider(package / "providers", 35, 99)
    alternate = work / "alternate"
    provider(alternate, 71, 113)
    make_inputs(package)
    originals = sorted(p.name for p in package.iterdir() if p.is_file())
    program = work / "program"
    program.mkdir()
    programs = program_inputs(program)
    results = {}
    outputs = {}
    for editor, loc in (editors | variants).items():
        binary = loc
        env = clean_env()
        if loc.suffix == ".zst":
            binary = work / "editor"
            subprocess.run(["zstd", "-qfd", loc, "-o", binary], check=True)
            binary.chmod(0o755)
        if editor in variants:
            env["LEAN_PATH"] = str(loc)
            command = [lean, "--run", MIXED / "Run.lean"]
        else:
            assert digest(binary.read_bytes()) == PINS[editor]
            command = [binary]
        for src in programs:
            original = src.read_bytes()
            for request in ("x", "abCdef"):
                key = "-".join([editor, src.name, request])
                out = program / key
                out.write_bytes(b"sentinel")
                p = subprocess.run([*command, "--set-rpath", request, "--output", out, src],
                                   env=env, capture_output=True, timeout=60)
                data = out.read_bytes()
                row = {"original": digest(original), "status": p.returncode, "diagnostic": p.stderr.decode().strip(),
                       "size": len(data), "sha256": digest(data)}
                if p.returncode:
                    assert data == b"sentinel"
                else:
                    row["entryAndAliasStatus"] = program_observations(out)
                    text = subprocess.check_output(["readelf", "-dW", out])
                    assert b"[" + request.encode() + b"]" in text and b"[riginal/long]" in text
                assert src.read_bytes() == original
                results[key] = row
        for name in originals:
            src = package / name
            original = src.read_bytes()
            for flags, mode in [([], "run"), (["--force-rpath"], "force")]:
                key = "-".join([editor, name, mode])
                out = package / key
                out.write_bytes(b"sentinel")
                p = subprocess.run([*command, *flags, "--set-rpath", REQUEST.decode(),
                                    "--output", out, src], env=env, capture_output=True, timeout=60)
                data = out.read_bytes()
                row = {"original": digest(original), "status": p.returncode, "diagnostic": p.stderr.decode().strip(),
                       "size": len(data), "sha256": digest(data)}
                assert src.read_bytes() == original
                if p.returncode:
                    assert data == b"sentinel"
                else:
                    dynamic = subprocess.check_output(["readelf", "-dW", out], stderr=subprocess.DEVNULL)
                    assert b"[libhiapi.so]" in dynamic and b"["+REQUEST+b"]" in dynamic
                    assert (b"(RUNPATH)" if mode == "run" else b"(RPATH)") in dynamic
                    outputs[key] = row
                results[key] = row
        if binary != loc:
            binary.unlink()
    moved = work / "moved"
    package.rename(moved)
    for name in originals:
        source = moved / name
        page_index = 144 if name.endswith(("page-shared", "both-shared")) else 31
        observed = execution(source, None)
        alternate_read = execution(source, alternate)
        assert observed == [0, f"35 99 [29] [{page_index}]", []], (name, observed)
        assert alternate_read == [0, f"71 113 [29] [{page_index}]", []]
        results["original-"+name] = {"sha256": digest(source.read_bytes()), "relocated": observed,
                                   "withAlternate": alternate_read}
    for name, row in outputs.items():
        row["relocated"] = execution(moved/name, None)
        row["withAlternate"] = execution(moved/name, alternate)
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for editor in PINS:
        parser.add_argument(editor, type=lambda s: Path(s).resolve())
    parser.add_argument("--stock", type=Path, help="optional 15113183 VM library")
    parser.add_argument("--indexed", type=Path, help="optional role-index VM library, same SDK")
    parser.add_argument("--lean", type=Path, help="Lean 4.29.1 executable for VM runs")
    args = parser.parse_args()
    variants = {key: v.resolve() for key in ("stock", "indexed") if (v := getattr(args, key))}
    if variants and not args.lean:
        parser.error("the reviewed VMs require --lean")
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    with tempfile.TemporaryDirectory(prefix="versioned-name-origins-") as tmp:
        print(json.dumps(compare(Path(tmp), {k: getattr(args, k) for k in PINS}, variants, args.lean), indent=2, sort_keys=True))
