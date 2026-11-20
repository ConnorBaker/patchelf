"""Observe a read-only LOAD byte before and after an installed Nix path edit."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import sys

support = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(support))
from client import native


def read_only_gap(data):
    phoff, shoff = struct.unpack_from("<QQ", data, 32)
    phsize, phnum, shsize, shnum = struct.unpack_from("<4H", data, 54)
    segments = [struct.unpack_from("<II6Q", data, phoff + i * phsize) for i in range(phnum)]
    sections = [struct.unpack_from("<II4QII2Q", data, shoff + i * shsize) for i in range(shnum)]
    occupied = [(0, 64), (phoff, phoff + phsize * phnum), (shoff, shoff + shsize * shnum)]
    occupied.extend((s[4], s[4] + s[5]) for s in sections if s[1] != 8 and s[5])
    occupied.extend((p[2], p[2] + p[5]) for p in segments if p[0] != 1 and p[5])
    for kind, flags, offset, _, _, filesz, _, _ in segments:
        if kind == 1 and flags == 4:
            for pos in range(offset, offset + filesz):
                if data[pos] == 0 and all(pos < lo or hi <= pos for lo, hi in occupied):
                    return pos
    raise ValueError("no zero-filled gap in a read-only LOAD")


def runtime_observation(work, label, pos, observer):
    file = work / label
    env = os.environ.copy()
    for name in ("LD_LIBRARY_PATH", "LD_AUDIT", "LD_DEBUG", "NIX_CONFIG", "NIX_REMOTE", "NIX_PATH"):
        env.pop(name, None)
    env.update(ELF_OBSERVED_FILE_OFFSET=str(pos), LD_PRELOAD=str(observer), HOME=str(work),
               NIX_USER_CONF_FILES="/dev/null", NIX_CONF_DIR=str(work / "no-conf"))
    command = [file, "--extra-experimental-features", "nix-command", "--offline", "--store",
               "dummy://", "store", "info", "--json"]
    run = subprocess.run(command, capture_output=True, text=True, env=env, check=True, timeout=90)
    loaded = [int(line.split("=")[1]) for line in run.stderr.splitlines() if line.startswith("main-loaded-byte=")]
    assert loaded == [file.read_bytes()[pos]]
    return dict(file=label, observed=loaded, store=json.loads(run.stdout))


def main():
    work, editor, upstream, observer = (Path(arg).resolve() for arg in sys.argv[1:])
    work.mkdir()
    sources = json.loads(gzip.decompress((support.parent / "requests.json.gz").read_bytes()))["sources"]
    meta = sources["cli"]
    original = Path(meta["path"])
    data = original.read_bytes()
    assert hashlib.sha256(data).hexdigest() == meta["sha256"]
    pos = read_only_gap(data)
    modified = bytearray(data)
    modified[pos] = 165
    source = work / "marked"
    source.write_bytes(modified)
    source.chmod(0o755)
    provider = Path(meta["provider"])
    request = ":".join("$ORIGIN/providers" if component == str(provider.parent) else component
                       for component in meta["declared"]["path"].split(":"))
    results = []
    for label, tool in (("ordinary", editor), ("upstream", upstream)):
        folder = work / label
        (folder / "providers").mkdir(parents=True)
        (folder / "providers" / provider.name).symlink_to(provider)
        out = folder / "nix"
        run = subprocess.run([tool, "--set-rpath", request, "--output", out, source],
                             capture_output=True, text=True, check=True, timeout=180)
        out.chmod(0o755)
        emitted = out.read_bytes()
        result = native(out, "cli", provider, original)
        assert result[0] == 0 and result[2]
        results.append(dict(editor=label, status=run.returncode, stderr=run.stderr,
                            length=len(emitted), byte=emitted[pos],
                            digest=hashlib.sha256(emitted).hexdigest(), native=result))
    clients = [runtime_observation(work, label, pos, observer)
               for label in ("marked", "ordinary/nix", "upstream/nix")]
    print(json.dumps(dict(pos=pos, original_byte=data[pos], source_byte=modified[pos],
                          source_digest=hashlib.sha256(modified).hexdigest(), rows=results,
                          runtime=clients), indent=2))


if __name__ == "__main__":
    main()
