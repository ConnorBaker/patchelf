"""Move a real Nix Bash package, then expose an absolute fallback one provider at a time."""
from pathlib import Path
import hashlib
import json
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from installed_bash import NEW, ORIGINAL, dynamic, guest, paths


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def needed(image):
    """The original ELF64LE fixture has exactly one DYNAMIC and linked pool."""
    rows, pool = dynamic(image)
    result = []
    for _, tag, value in rows:
        if tag == 0:
            break
        if tag == 1:
            start = pool + value
            result.append(image[start:image.index(0,start)].decode())
    return result


def search_alias(exe, root, alias, names):
    env = {"LC_ALL":"C", "LD_LIBRARY_PATH":str(alias)}
    version = subprocess.check_output(
        [exe, "--noprofile", "--norc", "-c", 'printf %s "$BASH_VERSION"'], env=env, text=True)
    assert version == "5.3.20(1)-release"
    trace = subprocess.check_output([exe], env={**env, "LD_TRACE_LOADED_OBJECTS":"1"}, text=True)
    result = {}
    for name in names:
        line, = [r.strip() for r in trace.splitlines() if r.strip().startswith(name + " => ")]
        opened = Path(line.split(" => ")[1].split(" (")[0])
        relative = opened.resolve().relative_to(root)
        assert relative == Path("lib") / name
        result[name] = {"opened_via_environment": opened.parent == alias,
                        "resolved_private_target": str(relative)}
    return result


def check(source, editor):
    original = source.read_bytes()
    assert digest(source) == ORIGINAL
    [(tag, store)] = paths(original)
    direct = needed(original)
    assert tag == 29 and direct == ["libdl.so.2","libc.so.6","ld-linux-aarch64.so.1"]
    names = [name for name in direct if name in {"libdl.so.2","libc.so.6"}]
    with TemporaryDirectory() as tmp:
        root = Path(tmp) / "package"
        (root/"bin").mkdir(parents=True)
        (root/"lib").mkdir()
        for name in names:
            shutil.copyfile(Path(store)/name,root/"lib"/name)
        exe = root/"bin/bash"
        subprocess.run([editor,"--set-rpath",f"{NEW}:{store}","--output",exe,source],check=True)
        exe.chmod(0o755)
        assert needed(exe.read_bytes()) == direct
        def snapshot():
            observed = guest(exe)
            rows = []
            for name in names:
                loc = observed["resolved"][name]
                target = root/loc.removeprefix("<package>/") if loc.startswith("<package>/") else Path(loc)
                rows.append([name,loc,digest(target)])
            return rows
        private = snapshot()
        earlier = root.parent / "earlier"
        earlier.mkdir()
        for name in names:
            (earlier / name).symlink_to(Path("../package/lib") / name)
        early_hits = search_alias(exe, root, earlier, names)
        assert all(row["opened_via_environment"] for row in early_hits.values())
        before = root
        root = Path(tmp)/"moved with space"
        before.rename(root)
        exe = root/"bin/bash"
        moved = snapshot()
        after_move = search_alias(exe, root, earlier, names)
        assert all(not row["opened_via_environment"] for row in after_move.values())
        assert all((earlier / name).is_symlink() and not (earlier / name).exists() for name in names)
        assert private == moved
        assert all(loc == "<package>/lib/" + name for name,loc,_ in moved)
        (root/"lib"/names[0]).unlink()
        mixed = snapshot()
        assert mixed[0] == [names[0],str((Path(store)/names[0]).resolve()),moved[0][2]]
        assert mixed[1] == moved[1]
        return {"source":ORIGINAL,"output":digest(exe),"request":f"{NEW}:{store}",
                "direct_needed":direct,"before":private,"moved":moved,"withdraw_first":mixed,
                "earlier_alias_before":early_hits,"earlier_alias_after":after_move}

if __name__ == "__main__":
    source, *editors = [Path(arg).resolve() for arg in sys.argv[1:]]
    if not editors:
        sys.exit("supply the original Bash and at least one patchelf executable")
    print(json.dumps({digest(e):check(source,e) for e in editors},indent=2))
