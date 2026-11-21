"""Run the two native editors, then test which installed filter the i386 guest opens."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
p = argparse.ArgumentParser(description=__doc__)
for name in ("selected", "upstream", "qemu", "sysroot"):
    p.add_argument("--" + name, required=True, type=Path)
p.add_argument("--candidate", type=Path, help="also verify the joined ecbf89d1 native editor")
args = p.parse_args()


def checked(data, digest):
    assert hashlib.sha256(data).hexdigest() == digest
    return data


def fixture(name, digest):
    return checked(gzip.decompress((HERE / (name + ".elf.gz")).read_bytes()), digest)


original = fixture("original", "e98ed1738515226447b8f204639c4c9e11c4bfc9c124e88f8591ae160611794f")
repair = fixture("repair", "f740e533d78b770ebeb747319ae29a3b813b707facbd3776469eab7c0f4d2731")
checked(args.qemu.read_bytes(), "ba5348ee1995a633cfbb00cfe26742cd86aa4facb1eedae2d89f6d93f736d483")
checked((args.sysroot / "lib/ld-linux.so.2").read_bytes(), "2475ee4a5f8337f1d64054826f7867725709aaf500a74c171ee5e084b8ce31bc")
names = ("libchoice.so", "VER_2")
with tarfile.open(HERE.parents[1] / "fixtures.tar.gz") as archive:
    providers = (checked(archive.extractfile("a/libchoice.so").read(), "ccaa039dadfb29e6b8b2a0483eb052ff27d919e1cddc0a16979d2f57cddc45f7"),
                 checked(archive.extractfile("a/foo.so").read(), "bc98b59c8f96191eab13e4373404155c5ae4b83b0cbbd53b1dccf21b7227e1e1"))

with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    source = root / "original"
    source.write_bytes(original)
    images = {"original": original, "repair": repair}
    for label, tool, exe_sha, output_sha in (
        ("selected", args.selected, "c08a20f024939600f0176b6515faeb9d8196accbcf79f8bd39c83c9d47082d5c", "cedcaaf90e55fb31c15363008cc6456f691366e92ff6ffb54492158e6b79560f"),
        ("upstream", args.upstream, "48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261", "a5bc5d98b3abca7c1827a8f16f5fd4b5336c92d5e06d1968b96ff63a455b91b6"),
    ):
        checked(tool.read_bytes(), exe_sha)
        out = root / label
        subprocess.run([tool.resolve(), "--set-rpath", "$ORIGIN/b", "--replace-needed",
                        "libchoice.so", "VER_2", "--output", out, source], check=True)
        images[label] = checked(out.read_bytes(), output_sha)
        assert source.read_bytes() == original
    if args.candidate is not None:
        checked(args.candidate.read_bytes(), "da9371eb6c5d0385f281b9db1b96b9513dd03b576bb307c425f01a24b89a5fdc")
        out = root / "joined"
        subprocess.run([args.candidate.resolve(), "--set-rpath", "$ORIGIN/b", "--replace-needed",
                        "libchoice.so", "VER_2", "--output", out, source], check=True)
        images["repair"] = out.read_bytes()
        assert images["repair"] == repair and source.read_bytes() == original
    for role in ("a", "b"):
        directory = root / role
        directory.mkdir()
        for name, data in zip(names, providers):
            (directory / name).write_bytes(data)
    rows = []
    for label, data in images.items():
        app = root / "app"
        app.write_bytes(data)
        app.chmod(0o755)
        for available in ("", "a", "b", "ab"):
            for role in ("a", "b"):
                for letter, provider in zip("ab", providers):
                    filtee = root / role / letter
                    if letter in available:
                        filtee.write_bytes(provider)
                    else:
                        filtee.unlink(missing_ok=True)
            for eager in (False, True):
                cmd = [args.qemu.resolve(), "-L", args.sysroot.resolve()]
                if eager:
                    cmd.extend(["-E", "LD_BIND_NOW=1"])
                result = subprocess.run([*cmd, app], cwd=root, capture_output=True, timeout=10)
                requested = {"original": "a", "repair": "a", "selected": "b", "upstream": "Z"*33}[label]
                expected = (35 if requested == "a" else 88) if requested in available else 127
                assert result.returncode == expected and not result.stdout
                if expected == 127:
                    assert ("libraries: " + requested + ":").encode() in result.stderr
                else:
                    assert not result.stderr
                rows.append([label, available, eager, result.returncode, requested if expected == 127 else None])
    print(json.dumps(rows, indent=2))
