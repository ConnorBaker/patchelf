"""Optional Linux/Nix replay of registered references after replacing RUNPATH."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from needed_version import upstream
from path_policy import roots
from replacement_command import COMMAND
from needed_wire import run


def exercise(work, theory, reference, suffixes=False):
    store = work / "store"
    env = {"PATH":os.environ["PATH"], "LC_ALL":"C", "NIX_REMOTE":"local",
           "NIX_CONFIG":"sandbox = false\nbuild-users-group =\nsubstituters =\n"}
    for key, directory in [("HOME","home"), ("XDG_CACHE_HOME","cache"), ("NIX_STORE_DIR","store"),
                           ("NIX_STATE_DIR","state"), ("NIX_LOG_DIR","log"), ("NIX_CONF_DIR","conf")]:
        (work / directory).mkdir()
        env[key] = str(work / directory)
    def nix(*args):
        return subprocess.run(args, env=env, capture_output=True, text=True, check=True).stdout.strip()
    provider = work / "provider"
    (provider / "lib").mkdir(parents=True)
    target = Path(nix("nix-store","--add",provider))
    assert target.parent == store
    old = str(target / "lib").encode()
    expression = work / "scan.nix"
    expression.write_text('''{ elf, target, admit }: derivation {
      name = "scanned-library"; system = builtins.currentSystem; builder = "/bin/sh";
      args = [ "-c" ''/bin/cp "$package" "$out"'' ];
      package = builtins.path { path = /. + elf; name = "elf"; };
      provider = if admit then builtins.storePath target else "";
    }''')

    def register(file, admit=True):
        drv = nix("nix-instantiate","--eval-store","local",expression,"--argstr","elf",str(file),
                  "--argstr","target",str(target),"--arg","admit","true" if admit else "false")
        assert Path(drv).parent == store
        for query in ("--references","--requisites"):
            assert (str(target) in nix("nix-store","-q",query,drv).splitlines()) == admit
        output = Path(nix("nix-store","--realise",drv))
        assert output.parent == store and output.read_bytes() == file.read_bytes()
        refs = set(nix("nix-store","-q","--references",output).splitlines())
        assert refs <= {str(target)}
        assert (str(target) in nix("nix-store","-q","--requisites",output).splitlines()) == bool(refs)
        return {"sha256":hashlib.sha256(output.read_bytes()).hexdigest(),
                "references":[Path(ref).name for ref in sorted(refs)]}

    def check_output(tool, file, soname):
        assert run(tool,"--print-rpath",file).stdout == b"A\n"
        assert run(tool,"--print-soname",file).stdout == (soname+b"\n" if soname else b"")
        if soname:
            probe = "import ctypes,sys; original=ctypes.CDLL(sys.argv[1]); print(ctypes.CDLL(sys.argv[2]).A())"
            assert run(sys.executable,"-c",probe,file,soname,cwd=work).stdout == b"31\n"

    cases = {}
    key = target.name[:32].encode()
    modes = [("unshared",b""),("shared",old)]
    if suffixes:
        at = old.index(key)
        modes += [("hash32_suffix",old[at:]),("hash31_suffix",old[at+1:])]
    for mode, soname in modes:
        src, out = work/"source.so", work/"edited.so"
        flags = [b"-Wl,-rpath,"+old] + ([b"-Wl,-soname,"+soname] if soname else [])
        run("cc","-shared","-fPIC","-nostdlib",*flags,"-x","c","-","-o",src,
            input=b"int A(void){return 31;}")
        paths, fields, _ = roots(src.read_bytes())
        words = {tag:i for tag,i,_ in fields}
        assert paths == [(29,old)] and (14 in words) == bool(soname)
        if soname:
            assert words[14] == words[29] + len(old) - len(soname)
        observations = {"original":register(src)}
        assert observations["original"]["references"] == [target.name]
        if mode == "unshared":
            control = register(src, admit=False)
            assert control == {"sha256":observations["original"]["sha256"], "references":[]}
            observations["same_bytes_without_input"] = control
        for label, tool in [("upstream",reference),("theory",theory)]:
            run(tool,"--set-rpath","A","--output",out,src)
            check_output(tool, out, soname)
            observations[label] = register(out)
            if key in soname:
                assert observations[label]["references"] == [target.name]
            if label == "upstream" and mode == "unshared":
                assert observations[label]["references"] == []
            if label == "upstream" and mode == "hash31_suffix" and observations[label]["references"]:
                raw = out.read_bytes()
                assert raw.count(key) == 1
                alternative = work/"one-byte.so"
                alternative.write_bytes(raw.replace(key, b"X"+key[1:]))
                check_output(tool, alternative, soname)
                observations["one_byte_alternative"] = register(alternative)
                assert observations["one_byte_alternative"]["references"] == []
        cases[mode] = observations
    return {"nix":nix("nix-store","--version"), "admitted_provider":target.name, "cases":cases}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--theory", type=Path, default=COMMAND)
    parser.add_argument("--upstream", type=Path, help="use a prebuilt pinned upstream patchelf")
    parser.add_argument("--require-retirement", action="store_true",
                        help="require Nix to drop the unshared provider and, with --suffix-boundary, the 31-character case")
    parser.add_argument("--suffix-boundary", action="store_true",
                        help="also retain SONAME suffixes containing 32 or 31 of the provider hash characters")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="nix-rpath-") as tmp:
        work = Path(tmp)
        cpp = args.upstream.resolve() if args.upstream else upstream(work)
        result = exercise(work,args.theory.resolve(),cpp,args.suffix_boundary)
        print(json.dumps(result, indent=2))
        if args.require_retirement:
            assert not result["cases"]["unshared"]["theory"]["references"], "Nix retained the unshared old RUNPATH provider"
            if args.suffix_boundary:
                assert not result["cases"]["hash31_suffix"]["theory"]["references"], "Nix retained the provider behind a 31-character SONAME suffix"
