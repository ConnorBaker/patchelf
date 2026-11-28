"""Rebuild the three i386 relocation readers and compare their normal SET on the GNU loader."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import resource
import runpy
import signal
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
POINTER = runpy.run_path(str(HERE / "i386-private-plt.py"))
GUEST = POINTER["guest"]
VERSIONS = (
    ("ordered", "i386-ordered-word.patch", "2dc9fb929d98c1134ef81f437cec735f2cbfc6253f859eb1e4a8fd6cb7731e5e"),
    ("coordinates", "i386-coordinate-input.patch", "67f14e999930c82197f83801ba331ac04e6170b56ea0b3eaec89eefb3bdeb8c1"),
    ("lifetime", "i386-dynamic-lifetime.patch", "372511769c294f0f765c2c0131b7905fd62d783787ec4a238173dd81b124f739"),
)


def prepare(work, target):
    POINTER["prepare"](work)
    module = work / "theory/ElfTheory/RelocationTargets.lean"
    for variant, patch, digest in VERSIONS:
        subprocess.run(["patch", "-s", "-p1", "-i", HERE / patch], cwd=work, check=True)
        assert sha256(module.read_bytes()).hexdigest() == digest
        if variant == target:
            return


def compare(tools, work):
    qemu, root, _, library = GUEST["guest_kit"](work)
    run = GUEST["run"]
    providers = work / "providers"
    providers.mkdir()
    (providers / "libc.so.6").symlink_to(library)
    stock = (GUEST["FIXTURES"] / "no-rpath-i386").read_bytes()
    elf = GUEST["Elf"](stock)
    _, rel = elf.section(b".rel.dyn")
    _, jumps = elf.section(b".rel.plt")
    slot, = struct.unpack_from("<I", stock, jumps[4])
    _, dyn = elf.program(2)
    dynamic = {struct.unpack_from("<I", stock, i)[0]: i
               for i in range(dyn[1], dyn[1] + dyn[4], 8)}
    debug = dynamic[21]
    debug_va = dyn[2] + debug - dyn[1]
    private_va = 0x09000000 + debug

    def run_modes(file, statuses, original):
        search = ["-E", f"LD_LIBRARY_PATH={providers}"] if original else []
        for eager, status in zip(([], ["-E", "LD_BIND_NOW=1"]), statuses, strict=True):
            stdout, _ = run(qemu, "-L", root, *search, *eager, file, status=status)
            if status == 0:
                assert stdout == b"Hello world\n"

    def case(label, data, accepted, statuses):
        source, output = work / "original", work / "edited"
        source.write_bytes(data)
        source.chmod(0o755)
        run_modes(source, statuses, True)
        observed = {}
        for (version, _, _), tool, ok in zip(VERSIONS, tools, accepted, strict=True):
            if tool is None:
                continue
            output.write_bytes(b"prior file")
            output.chmod(0o755)
            run(tool, "--set-rpath", "$ORIGIN/providers", "--output", output, source, status=0 if ok else 1)
            if ok:
                stdout, _ = run(tool, "--print-rpath", "--print-needed", output)
                assert stdout == b"$ORIGIN/providers\nlibc.so.6\n"
                run_modes(output, statuses, False)
            else:
                assert output.read_bytes() == b"prior file"
            observed[version] = ok
        print(label, statuses, observed)

    works, segv = (0, 0), -signal.SIGSEGV
    for name, virtual, kind, accepted, statuses in (
        ("same relative", slot, 8, (True, True, True), works),
        ("partial relative", slot + 1, 8, (True, True, True), works),
        ("same weak definition", slot, 0x206, (False, False, False), (segv, 0)),
        ("partial weak definition", slot + 1, 0x206, (False, False, False), (segv, 0)),
        ("adjacent weak definition", slot + 12, 0x206, (True, True, True), works),
        ("private relocation-table alias", rel[3] + 4096, 0x206, (False, True, True), works),
    ):
        data = bytearray(stock)
        struct.pack_into("<II", data, rel[4], virtual, kind)
        case(name, data, accepted, statuses)

    # Each input maps the same file region into two independent virtual instances.
    with_private = bytearray(stock)
    struct.pack_into("<8I", with_private, elf.programs[-1][0], 1, debug, private_va, private_va, 8, 8, 4, 4096)
    case("independent LOAD with ordinary REL", with_private, (True, True, True), works)
    for name, virtual, accepted, statuses in (
        ("DT_DEBUG storage", debug_va, (False, True, False), (segv, segv)),
        ("private DT_DEBUG copy", private_va, (False, True, True), works),
    ):
        data = with_private.copy()
        struct.pack_into("<I", data, dynamic[17] + 4, virtual)
        case(name, data, accepted, statuses)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="action", required=True)
    preparer = modes.add_parser("prepare")
    preparer.add_argument("variant", choices=[v for v, _, _ in VERSIONS])
    preparer.add_argument("work", type=Path)
    check = modes.add_parser("check")
    check.add_argument("lifetime", type=Path)
    check.add_argument("--ordered", type=Path)
    check.add_argument("--coordinates", type=Path)
    args = parser.parse_args()
    if args.action == "prepare":
        prepare(args.work.resolve(), args.variant)
    else:
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        with TemporaryDirectory(prefix="elf-i386-word-") as tmp:
            compare([p and p.resolve() for p in (args.ordered, args.coordinates, args.lifetime)], Path(tmp))
