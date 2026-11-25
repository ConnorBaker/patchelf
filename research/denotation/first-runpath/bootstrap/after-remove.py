"""Compare the same public SET on two running, pathless interpreter images."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def call(args, env=None):
    return subprocess.run(args, env=env, capture_output=True, text=True)


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def compare(editor, original):
    with TemporaryDirectory(prefix="elf-interpreter-") as directory:
        work = Path(directory)
        loader, app, source = (work / n for n in ("loader", "client", "client.c"))
        source.write_text('#include <stdio.h>\nint main(void) { puts("entered package"); return 29; }\n')
        subprocess.run(["cc", source, "-Wl,--dynamic-linker," + str(loader), "-o", app], check=True)
        assert call([editor, "--print-interpreter", app]).stdout.strip() == str(loader)
        host = {"PATH": os.defpath, "LC_ALL": "C"}
        env = host | {"LD_LIBRARY_PATH": str(original.parent)}
        result = {}
        path = "$ORIGIN/lib"
        for keep in (False, True):
            loader.write_bytes(original.read_bytes())
            loader.chmod(0o755)
            stages = {}
            steps = (("original", []),
                     ("set", (["--no-clobber-old-sections"] if keep else []) + ["--set-rpath", path]),
                     ("remove", ["--remove-rpath"]),
                     ("repeat_set", ["--set-rpath", path]))
            for name, args in steps:
                if args:
                    edit = call([editor, *args, loader], host)
                    assert (edit.returncode, edit.stdout, edit.stderr) == (0, "", ""), edit
                reads = {}
                for query in ("os-abi", "execstack", "soname", "needed", "rpath"):
                    read = call([editor, "--print-" + query, loader], host)
                    assert (read.returncode, read.stderr) == (0, ""), read
                    reads[query] = read.stdout
                want_path = path if name in ("set", "repeat_set") else ""
                assert reads["rpath"] == want_path + "\n"
                headers = subprocess.check_output(["readelf", "-lW", loader], text=True)
                active, = [int(line.split()[2], 16) for line in headers.splitlines()
                           if line.strip().startswith("DYNAMIC ")]
                kernel, explicit = (call(argv, env) for argv in ([app], [loader, app]))
                outcomes = {(p.returncode, p.stdout, p.stderr) for p in (kernel, explicit)}
                assert len(outcomes) == 1
                if keep or not want_path:
                    assert outcomes == {(29, "entered package\n", "")}, outcomes
                else:
                    assert kernel.returncode == 127 and not kernel.stdout and "info[DT_RUNPATH] == NULL" in kernel.stderr
                stages[name] = dict(sha256=digest(loader), active_dynamic_va=active,
                                    public_reads=reads, kernel_and_explicit=kernel.returncode)
            result["detached" if keep else "ordinary"] = stages
        ordinary, detached = result["ordinary"], result["detached"]
        for stage in ("original", "set", "remove", "repeat_set"):
            assert ordinary[stage]["public_reads"] == detached[stage]["public_reads"]
        for branch in (ordinary, detached):
            assert branch["remove"]["public_reads"] == branch["original"]["public_reads"]
        assert ordinary["remove"]["active_dynamic_va"] == ordinary["original"]["active_dynamic_va"]
        assert detached["remove"]["active_dynamic_va"] != detached["original"]["active_dynamic_va"]
        return result


if __name__ == "__main__":
    editor, *loaders = map(Path, sys.argv[1:])
    if not loaders:
        raise SystemExit("usage: after-remove.py EDITOR LOADER [LOADER ...]")
    print(json.dumps({"editor_sha256": digest(editor),
                      "loaders": {str(p): compare(editor.resolve(), p) for p in loaders}}, indent=2))
