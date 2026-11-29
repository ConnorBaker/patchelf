"""Check explicit publication on GNU/Linux. Pass the Lean and upstream executables in that order."""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def check(lean, upstream, root):
    source, destination = root / "input", root / "output"
    env = {"PATH": os.defpath, "LC_ALL": "C"}
    sentinel = b"existing destination\n"

    def invoke(tool, *args):
        destination.write_bytes(sentinel)
        destination.chmod(0o755)
        return subprocess.run([tool, *args, "--output", destination, source],
                              env=env, capture_output=True)

    # GNU split-debug companions may retain program headers pointing beyond EOF.
    subprocess.run(["objcopy", "--only-keep-debug", "/bin/cat", source], check=True, env=env)
    companion = source.read_bytes()
    for tool in (lean, upstream):
        result = invoke(tool)
        assert (result.returncode, result.stdout, result.stderr) == (0, b"", b""), result
        assert source.read_bytes() == destination.read_bytes() == companion

    data = bytearray(Path("/bin/cat").read_bytes())
    assert data[:4] == b"\x7fELF"
    width, field = {1: (4, 32), 2: (8, 40)}[data[4]]
    order = {1: "little", 2: "big"}[data[5]]
    abi = {0: "System V", 3: "Linux"}[data[7]]
    data[field:field + width] = (len(data) + 1).to_bytes(width, order)
    source.write_bytes(data)
    source.chmod(0o755)

    def run_cat(executable):
        guest = subprocess.run([executable], input=b"still running\n", capture_output=True, env=env)
        assert (guest.returncode, guest.stdout, guest.stderr) == (0, b"still running\n", b""), guest

    run_cat(source)
    # An explicit setter interprets the ABI byte even when publication is byte-identical.
    result = invoke(lean, "--print-os-abi", "--set-os-abi", abi)
    assert (result.returncode, result.stdout, result.stderr) == (0, (abi + "\n").encode(), b""), result
    assert destination.read_bytes() == source.read_bytes() == data
    run_cat(destination)

    refused = (1, b"", b"patchelf: section header table out of bounds\n")
    # The C++ constructor validates the directories even for a same-valued header setter.
    for tool, args in ((upstream, ["--print-os-abi", "--set-os-abi", abi]),
                       (upstream, []), (lean, []),
                       (upstream, ["--print-os-abi"]), (lean, ["--print-os-abi"])):
        result = invoke(tool, *args)
        assert (result.returncode, result.stdout, result.stderr) == refused, result
        assert destination.read_bytes() == sentinel and source.read_bytes() == data


if __name__ == "__main__":
    with TemporaryDirectory() as temp:
        check(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), Path(temp))
