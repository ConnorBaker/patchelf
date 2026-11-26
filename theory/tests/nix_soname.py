"""Optional replay on the Nix xz 5.8.4 outputs. Override their paths with --xz and --liblzma."""
import argparse
import hashlib
import json
import lzma
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from needed_version import upstream
from needed_wire import ENV, run, tags
from replacement_command import COMMAND
from soname import sonames

XZ = Path("/nix/store/j9a98d3bs0wjwg0v4hrz8kfsmrxgdg7c-xz-5.8.4-bin/bin/xz")
LIBLZMA = Path("/nix/store/linhs507yd8g96sxp5n0lg8x211xxn18-xz-5.8.4/lib/liblzma.so.5")
OLD = b"liblzma.so.5"
PAYLOAD = b"relocatable Nix ELF version-owner witness\n" * 257


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def check(root, xz, library, theory, cpp):
    compressed = lzma.compress(PAYLOAD, format=lzma.FORMAT_XZ, check=lzma.CHECK_CRC64, preset=6)
    original = root / "original-private.bin"
    original.write_bytes(library.read_bytes())
    def decode(client, provider, expected):
        result = subprocess.run([client,"-dc"], input=compressed, capture_output=True, cwd=root,
                                env=ENV | {"LD_PRELOAD":str(provider)})
        assert result.returncode == expected, (result.returncode,result.stderr)
        if expected == 0:
            assert result.stdout == PAYLOAD, "decompression disagreed with the original bytes"
        else:
            assert not result.stdout
        return result

    def check_name(provider, name):
        assert sonames(provider) == [name]
        for editor in (theory, cpp):
            assert run(editor,"--print-soname",provider).stdout == name+b"\n"

    check_name(original, OLD)
    decode(xz, original, 0)
    cases = {}
    for alias in (b"lzma.so.5", b"qz.so"):
        assert not (root / alias.decode()).exists()
        client = root / "renamed-client"
        run(theory,"--replace-needed",OLD,alias,"--output",client,xz)
        client.chmod(0o755)
        needed, _ = tags(client)
        owners = re.findall(rb"File:\s+(\S+)",run("readelf","-VW",client).stdout)
        assert all(alias in names and OLD not in names for names in (needed,owners))
        missing = decode(client, original, 127)
        assert alias + b": cannot open shared object file" in missing.stderr

        published = root / "edited-private.bin"
        published.write_bytes(b"previous publication")
        flags = ["--set-soname",alias,"--output",published,original]
        lean = subprocess.run([theory,*flags],env=ENV,capture_output=True)
        if alias == b"qz.so":
            assert lean.returncode == 1 and published.read_bytes() == b"previous publication"
            editing_tool = "pinned C++ (theory refused)"
        else:
            assert lean.returncode == 0, lean.stderr
            check_name(published, alias)
            decode(client, published, 0)
            editing_tool = "theory"
        cpp_provider = root / "reference-private.bin"
        run(cpp,"--set-soname",alias,"--output",cpp_provider,original)
        check_name(cpp_provider, alias)
        decode(client, cpp_provider, 0)
        chosen = published if lean.returncode == 0 else cpp_provider
        cases[alias.decode()] = dict(consumer_sha256=digest(client), published_by=editing_tool,
                                     published_sha256=digest(chosen), size=chosen.stat().st_size,
                                     preload_original_exit=missing.returncode, preload_published_exit=0)
    assert original.read_bytes() == library.read_bytes()
    return dict(original_client=str(xz), original_provider=str(library), original_provider_sha256=digest(original),
                decoded_bytes=len(PAYLOAD), decoded_sha256=hashlib.sha256(PAYLOAD).hexdigest(), cases=cases)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--xz", type=Path, default=XZ)
    parser.add_argument("--liblzma", type=Path, default=LIBLZMA)
    parser.add_argument("--theory", type=Path, default=COMMAND)
    parser.add_argument("--upstream", type=Path, help="use a prebuilt pinned upstream patchelf")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="nix-xz-soname-") as tmp:
        root = Path(tmp)
        reference = args.upstream.resolve() if args.upstream else upstream(root)
        print(json.dumps(check(root,args.xz.absolute(),args.liblzma.absolute(),args.theory.resolve(),reference),indent=2))
