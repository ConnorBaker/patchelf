"""Check order, request duplicates and an original NEEDED selected again under an actual guest loader."""
import argparse
import json
from pathlib import Path
import re
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for key in ("editor", "packages", "guests", "arm_client", "s390_client", "output"):
    parser.add_argument(key, type=Path)
a = parser.parse_args()
out = a.output.resolve()
out.mkdir(exist_ok=False)
observations = []
for arch, triple, emulator, loader, client in (
    ("armhf", "arm-linux-gnueabihf", "arm", "ld-linux-armhf.so.3", a.arm_client),
    ("s390x", "s390x-linux-gnu", "s390x", "ld64.so.1", a.s390_client),
):
    src = a.packages / arch / "usr/lib" / triple / "libz.so.1.3.1"
    guest = a.guests / arch / "usr/lib" / triple
    z, aa = "libz-probe.so", "liba-probe.so"
    for label, additions in (("duplicate-option", [z, z]), ("distinct-options", [z, aa, z]),
                             ("existing-library", ["libc.so.6", aa])):
        d = out / f"{arch}-{label}"
        d.mkdir()
        providers = d / "providers"
        providers.mkdir()
        for name in (z, aa):
            (providers / name).symlink_to(guest / "libm.so.6")
        output = d / "libz.so.1"
        output.write_bytes(b"unchanged")
        cmd = [a.editor, "--set-rpath", "$ORIGIN/providers"]
        for name in additions:
            cmd.extend(["--add-needed", name])
        r = subprocess.run([*cmd, "--output", output, src], capture_output=True, text=True)
        row = dict(arch=arch, additions=additions, rc=r.returncode, error=r.stderr.strip(),
                   destination_unchanged=output.read_bytes() == b"unchanged")
        if r.returncode == 0:
            def refs(file):
                dynamic = subprocess.check_output(["readelf", "-Wd", file], text=True)
                return re.findall(r"\(NEEDED\).*?\[(.*?)\]", dynamic)
            argv = [a.guests / "usr/bin" / f"qemu-{emulator}-static", guest / loader,
                    "--inhibit-cache", "--library-path", f"{d}:{guest}", client]
            if arch == "armhf":
                argv.extend([output, "libz.so.1"])
            run = subprocess.run(argv, capture_output=True, text=True)
            row.update(actual=refs(output), expected=sorted(set(additions)) + refs(src), guest=run.returncode)
            withheld = []
            for name in set(additions) - {"libc.so.6"}:
                alias = providers / name
                alias.unlink()
                withheld.append([name, subprocess.run(argv, capture_output=True).returncode])
                alias.symlink_to(guest / "libm.so.6")
            row["without_provider"] = sorted(withheld)
        observations.append(row)
print(json.dumps(observations, indent=2))
