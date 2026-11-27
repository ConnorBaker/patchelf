"""Register the output bytes with an independently admissible store hash."""
import os
from pathlib import Path
import runpy
import subprocess


def registrar(root, provider=None):
    root.mkdir()
    env = {"PATH":os.environ["PATH"], "LC_ALL":"C", "NIX_REMOTE":"local",
           "NIX_CONFIG":"sandbox = false\nbuild-users-group =\nsubstituters =\n"}
    for key, d in [("HOME","home"),("NIX_STORE_DIR","store"),("NIX_STATE_DIR","state"),
                   ("NIX_LOG_DIR","log"),("NIX_CONF_DIR","conf"),("XDG_CACHE_HOME","cache")]:
        (root/d).mkdir()
        env[key] = str(root/d)
    def nix(*args):
        return subprocess.run(args,env=env,check=True,capture_output=True,text=True).stdout.strip()
    if provider is None:
        provider = root/"cache-storage-marker"
        provider.write_text("Independent admitted package reference\n")
    target = nix("nix-store","--add",provider)
    expr = root/"scan.nix"
    expr.write_text('''{ file, target, admit }: derivation {
      name = "residual"; system = builtins.currentSystem; builder = "/bin/sh";
      args = [ "-c" "/bin/cp $package $out" ];
      package = builtins.path { path = /. + file; name = "elf"; };
      candidate = if admit then builtins.storePath target else "";
    }''')
    def register(file, admit=True):
        drv = nix("nix-instantiate","--eval-store","local",expr,"--argstr","file",file,
                  "--argstr","target",target,"--arg","admit","true" if admit else "false")
        assert (target in nix("nix-store","-q","--requisites",drv).splitlines()) == admit
        out = Path(nix("nix-store","--realise",drv))
        assert out.read_bytes() == file.read_bytes()
        refs = set(nix("nix-store","-q","--references",out).splitlines())
        assert refs <= {target}
        assert (target in nix("nix-store","-q","--requisites",out).splitlines()) == (target in refs)
        return target in refs
    return Path(target).name[:32].encode(), register


def path_references(directory, inputs, selected, lib, env):
    """Compare final search paths and registered hashes with the same active packet."""
    here = Path(__file__).resolve().parent
    path = runpy.run_path(str(here/"residual-path.py"))
    package = path["PACKAGE"]
    run = package["run"]
    key, register = registrar(directory/"nix-path")
    original_hash = lib.parents[1].name[:32].encode()
    answers = []
    all_answers = []
    publications = []
    for original,extra in [(f,False) for f in inputs]+[(inputs[-1],True)]:
        data = original.read_bytes()
        named = dict(package["fixture"]["sections"](data))[package["CACHE"].encode()]
        packet = data[named[4]:named[4]+named[5]]
        programs = [p for _,p in package["rows"](data)]
        (note,) = [p for p in programs if p[0] == 4 and p[3] == named[3]]
        (mapped,) = [p[2]+note[3]-p[3] for p in programs if p[0] == 1 and
                     p[3] <= note[3] and note[3]+note[5] <= p[3]+p[5]]
        sites = {named[4],note[2],mapped}
        assert key not in data and packet.count(original_hash) == 1
        shift = packet.index(original_hash)
        marked = bytearray(data)
        for site in sites:
            assert data[site:site+len(packet)] == packet
            marked[site+shift:site+shift+len(key)] = key
        if extra:
            marked.extend(key)  # An independent original string outside every cache packet.
        case = directory/("register-"+original.stem+("-extra" if extra else ""))
        case.mkdir()
        for helper in ["call","observe"]:
            (case/helper).symlink_to(directory/helper)
        src, erased, out = (case/n for n in ["source.so","erased.so","result.so"])
        src.write_bytes(marked)
        assert run(selected,"--print-rpath",src).strip() == os.fsencode(lib.parent)
        version, before = run(case/"call",src).split()
        assert before == os.fsencode(lib) and register(src) and not register(src,admit=False)
        section, live, ident = package["observe"](src,lib,version)
        assert section == packet.replace(original_hash,key) and [r[2] for r in live] == [section]

        elected = case/"all-backings.so"
        subprocess.run(["lean","--run",here/"DedicatedPackageCheck.lean",src,erased,"certified",out,elected],
                       env=env,check=True)
        final = out.read_bytes()
        # Distinguish the exact retired packet copies. The caller's original RUNPATH still used lib.
        left = sorted(site+shift for site in sites if site != named[4])+([len(data)] if extra else [])
        assert final.count(key) == len(left) and all(final[i:i+len(key)] == key for i in left)
        assert all(final[site:site+len(packet)] == section for site in sites if site != named[4])
        admitted = register(out)
        assert admitted == bool(left) and not register(out,admit=False)
        path["relocate"](case,out,selected,lib,version,ident)
        assert (case/"moved/relocated.so").read_bytes() == final
        publications.append(out)
        if left and not extra:
            control = case/"single-byte-control"
            control.mkdir()
            for helper in ["call","observe"]:
                (control/helper).symlink_to(directory/helper)
            changed = bytearray(final)
            changed[left[0]] ^= 1
            other = control/"one-byte.so"
            other.write_bytes(changed)
            assert key not in changed and not register(other)
            path["relocate"](control,other,selected,lib,version,ident)
            publications.append(other)
        all_bytes = elected.read_bytes()
        assert all(all_bytes[site:site+len(packet)] == bytes(len(packet)) for site in sites)
        assert all_bytes.count(key) == int(extra) and (not extra or all_bytes[len(data):] == key)
        all_registered = register(elected)
        assert all_registered == extra and not register(elected,admit=False)
        all_case = case/"elected"
        all_case.mkdir()
        for helper in ["call","observe"]:
            (all_case/helper).symlink_to(directory/helper)
        path["relocate"](all_case,elected,selected,lib,version,ident)
        publications.append(elected)
        answers.append(admitted)
        all_answers.append(all_registered)
        print(original.name,"extra",extra,"packet offsets",sorted(sites),"named-retirement hash offsets",left,
              "named/elected registered",admitted,all_registered,"withheld",False,flush=True)
    assert answers == [False,True,True,True] and all_answers == [False,False,False,True]
    subprocess.run(["lean","--run",here/"DedicatedPackageCheck.lean","compare",*publications],env=env,check=True)
