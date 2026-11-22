"""Run one package command with different subscriptions to the original GNU symbol table."""
import hashlib
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from cases import NEEDED_WORD
from native import fixtures, loader
from upstream import watched


def check(lean, runner):
    repo = Path(subprocess.check_output(
        ["git", "-C", HERE, "rev-parse", "--show-toplevel"], text=True).strip())
    # 47 reads the path field and 50 reads the dependency field. Both originally read 200.
    subscriptions = [
        ("plain", [], 224, 224),
        ("path", [47], 224, 224),
        ("dependency", [50], 456, None),
        ("both", [47, 50], 456, None),
        ("reversed", [50, 47], 456, None),
        ("repeated", [50, 50], 456, None),
        ("missing", [999], None, None),
    ]
    with tempfile.TemporaryDirectory(prefix="patchelf-selected-symbol-") as tmp:
        root = Path(tmp)
        fixtures(repo, root)
        # A non-ELF package suffix exercises split and restore at the file boundary.
        (root / "trailer").write_bytes((root / "watch").read_bytes() + b"\0package trailer\xff\n")
        for kind in ("watch", "strict", "trailer"):
            src = root / kind
            original = src.read_bytes()
            assert [row[-1] for row in watched(src)] == [200, 200]
            loader(src)
            for label, enrolled, watch_code, strict_code in subscriptions:
                if kind == "trailer" and label not in ("plain", "dependency", "missing"):
                    continue
                code = strict_code if kind == "strict" else watch_code
                dst = root / f"{kind}-{label}"
                sentinel = b"destination before invocation\n"
                dst.write_bytes(sentinel)
                result = subprocess.run(
                    [lean, "--run", runner, *(f"25:{n}" for n in enrolled), "--",
                     "--replace-needed", "libboth.so", "libboth.so:x",
                     "--replace-needed", "libother.so", "libother.so:x", "--output", dst, src],
                    capture_output=True, text=True)
                assert src.read_bytes() == original, (kind, label, "source changed")
                data = dst.read_bytes()
                if code is None:
                    assert result.returncode == 1 and data == sentinel and result.stderr and not result.stdout, (
                        kind, label, result)
                else:
                    expected = bytearray(original)
                    struct.pack_into("<Q", expected, NEEDED_WORD, code)
                    assert result.returncode == 0 and data == expected and not result.stderr and not result.stdout, (
                        kind, label, result)
                    assert [row[-1] for row in watched(dst)] == [200, code % 256]
                    loader(dst)
                fields = [kind, label, str(result.returncode), hashlib.sha256(data).hexdigest()]
                print(" ".join(fields + result.stderr.strip().splitlines()), flush=True)

            # The ordinary command receives a valid request whose original spellings are absent.
            unchanged = root / f"{kind}-identity"
            unchanged.write_bytes(b"before identity")
            result = subprocess.run(
                [lean, "--run", runner, "25:50", "--", "--replace-needed",
                 "absent-from-both-pools", "unused", "--output", unchanged, src],
                capture_output=True, text=True)
            assert result.returncode == 0 and not result.stderr and not result.stdout, result
            assert unchanged.read_bytes() == src.read_bytes() == original
            loader(unchanged)
            print(kind, "identity", 0, hashlib.sha256(original).hexdigest(), flush=True)


if __name__ == "__main__":
    check(sys.argv[1], sys.argv[2] if len(sys.argv) > 2 else HERE / "FileRun.lean")
