"""Optional Linux/Nix replay of registered references after replacing RUNPATH."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from needed_version import provider as versioned_provider, upstream
from path_policy import roots
from replacement_command import COMMAND
from needed_wire import ENV, run


def exercise(work, theory, reference, suffixes=False, growth=None, force=False):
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
    if growth:
        versioned_provider(provider,"libold.so",17,"PACKAGE_1")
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

    if growth:
        return growing_paths(work,theory,growth,target,register)

    def check_output(tool, file, soname, address):
        assert run(tool,"--print-rpath",file).stdout == b"A\n"
        assert roots(file.read_bytes())[0] == [(15 if force else 29, b"A")]
        assert run(tool,"--print-soname",file).stdout == (soname+b"\n" if soname else b"")
        probe = """import ctypes as c, os, sys
binding = getattr(os, sys.argv[4])
library = c.CDLL(sys.argv[1], mode=binding)
assert library.A() == 31
if sys.argv[2]: assert c.CDLL(sys.argv[2], mode=binding | os.RTLD_NOLOAD)._handle == library._handle
info = (c.c_void_p * 4)()
assert c.CDLL(None).dladdr(c.cast(library.A, c.c_void_p), c.byref(info))
sys.stdout.buffer.write(c.string_at(info[1] + int(sys.argv[3]), 32))
"""
        lazy, now = [run(sys.executable,"-c",probe,file,soname,str(address),mode,cwd=work).stdout
                     for mode in ("RTLD_LAZY","RTLD_NOW")]
        assert lazy == now and len(lazy) == 32
        return lazy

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
        paths, fields, pool = roots(src.read_bytes())
        words = {tag:i for tag,i,_ in fields}
        address = words[5] + pool.index(key)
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
            flags = ["--force-rpath"] if force else []
            run(tool,*flags,"--set-rpath","A","--output",out,src)
            same = check_output(tool,out,soname,address)
            observations[label] = register(out)
            observations[label]["retained_hash_bytes_at_original_va"] = sum(a == b for a,b in zip(same,key))
            if key in soname:
                assert observations[label]["references"] == [target.name]
            if label == "upstream" and mode == "unshared":
                assert observations[label]["references"] == []
            if label == "upstream" and mode == "hash31_suffix" and observations[label]["references"]:
                raw = out.read_bytes()
                assert raw.count(key) == 1
                alternative = work/"one-byte.so"
                alternative.write_bytes(raw.replace(key, b"X"+key[1:]))
                check_output(tool,alternative,soname,address)
                observations["one_byte_alternative"] = register(alternative)
                assert observations["one_byte_alternative"]["references"] == []
        cases[mode] = observations
    return {"nix":nix("nix-store","--version"), "admitted_provider":target.name, "cases":cases}


def growing_paths(work, selected, broader, original_dir, register):
    """Use the same original for a direct growth or a fitting edit followed by growth."""
    short, long = "$ORIGIN/p", "$ORIGIN/"+"a"*110
    short_dir, long_dir = work/"p", work/("a"*110)
    for directory, answer in [(short_dir,29),(long_dir,43)]:
        directory.mkdir()
        versioned_provider(directory,"libold.so",answer,"PACKAGE_1")
    old = str(original_dir)
    key = original_dir.name[:32].encode()
    cases = {}
    guest = """import ctypes as c, os, sys
ld=c.CDLL(None)
ld.dlopen.argtypes=[c.c_char_p,c.c_int]
ld.dlopen.restype=c.c_void_p
ld.dlerror.restype=c.c_char_p
mode=getattr(os,sys.argv[5])
handle=ld.dlopen(os.fsencode(sys.argv[1]),mode)
if not handle: sys.exit(os.fsdecode(ld.dlerror()))
d=c.CDLL(None,handle=handle)
info=(c.c_void_p*4)()
assert c.CDLL(None).dladdr(c.cast(d.answer,c.c_void_p),c.byref(info))
assert os.path.samefile(c.string_at(info[0]),sys.argv[2])
if sys.argv[4]: assert ld.dlopen(os.fsencode(sys.argv[4]),mode|os.RTLD_NOLOAD)==handle
assert c.CDLL(None).dladdr(c.cast(d.call,c.c_void_p),c.byref(info))
print(d.call(),c.string_at(info[1]+int(sys.argv[3]),32).hex())
"""
    variants = [("plain",""),("alias",original_dir.name),("resident",long),("neighbor",long[:-1]+"b")]
    for variant,alias in variants:
        shared = variant=="alias"
        src = work/(variant+".so")
        run("cc","-shared","-fPIC","-nostdlib","-fuse-ld=bfd","-Wl,--build-id=none,--hash-style=both,--spare-dynamic-tags=5",
            "-Wl,-rpath,"+old,*(["-Wl,-soname,"+alias] if alias else []),"-x","c","-","-L"+old,"-lold","-o",src,
            input=b"extern int answer(void); int call(void){return answer();}")
        paths, fields, pool = roots(src.read_bytes())
        rows = {k:i for k,i,_ in fields}
        assert paths == [(29,old.encode())] and src.read_bytes().count(key)==1
        index = pool.index(key)
        va = rows[5]+index
        if shared: assert rows[14] == index
        if variant in ("resident","neighbor"):
            assert alias.encode()+b"\0" in pool and (long.encode()+b"\0" in pool)==(variant=="resident")
        if variant=="neighbor":
            resident = (work/"resident.so").read_bytes()
            assert resident.count(long.encode()+b"\0")==1
            assert resident.replace(long.encode()+b"\0",alias.encode()+b"\0")==src.read_bytes()
        def read(file, directory, answer):
            modes = [run(sys.executable,"-c",guest,file,directory/"libold.so",str(va),alias,binding).stdout
                     for binding in ("RTLD_LAZY","RTLD_NOW")]
            values = modes[0].split()
            assert modes[0]==modes[1] and int(values[0])==answer
            return bytes.fromhex(values[1].decode())
        assert read(src,original_dir,17)==key and register(src)["references"]==[original_dir.name]
        for label,tool in [("selected",selected),("broader",broader)]:
            fit = work/"fitting.so"
            for stage,file,path,prior,dest in [("fit",src,short,old,fit),("sequential",fit,long,short,work/"seq.so"),
                                              ("direct",src,long,old,work/"direct.so")]:
                args = ["--set-rpath",path,"--output"]
                quiet = run(tool,*args,dest,file)
                printed = work/"printed.so"
                assert not quiet.stdout and run(tool,"--print-rpath",*args,printed,file).stdout==prior.encode()+b"\n"
                raw = dest.read_bytes()
                assert printed.read_bytes()==raw and run(tool,"--print-rpath",dest).stdout==path.encode()+b"\n"
                assert run(tool,"--print-soname",dest).stdout == (alias.encode()+b"\n" if alias else b"")
                directory,answer = (short_dir,29) if stage=="fit" else (long_dir,43)
                original_bytes = read(dest,directory,answer)
                provider = directory/"libold.so"
                provider.rename(directory/"withdrawn")
                try:
                    missing = subprocess.run([sys.executable,"-c",guest,dest,provider,str(va),alias,"RTLD_NOW"],env=ENV,capture_output=True)
                    assert missing.returncode and b"libold.so: cannot open shared object file" in missing.stderr
                finally:
                    (directory/"withdrawn").rename(provider)
                occurrences = raw.count(key)
                refs = register(dest)["references"]
                assert refs == ([original_dir.name] if occurrences else [])
                assert not shared or refs
                if stage=="direct": assert not register(dest,admit=False)["references"]
                if variant=="resident" and stage=="direct" and occurrences==1:
                    # The counterfactual grants this one byte. The original-address reader can distinguish it.
                    altered = work/"one-byte.so"
                    altered.write_bytes(raw.replace(key,b"X"+key[1:]))
                    assert run(tool,"--print-rpath",altered).stdout==path.encode()+b"\n"
                    assert run(tool,"--print-soname",altered).stdout==alias.encode()+b"\n"
                    changed_bytes = read(altered,directory,answer)
                    if original_bytes==key: assert changed_bytes==b"X"+key[1:]
                    assert not register(altered)["references"]
                slots = {k:i for k,i,_ in roots(raw)[1]}
                cases[f"{src.name}/{label}/{stage}"] = dict(call=answer,occurrences=occurrences,
                    registered=bool(refs),original_bytes_retained=original_bytes==key,
                    runpath_index=slots[29],soname_index=slots.get(14))
    return {"eligible_provider":original_dir.name,"editors":{label:hashlib.sha256(tool.read_bytes()).hexdigest()
            for label,tool in [("selected",selected),("broader",broader)]},"observations":cases}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--theory", type=Path, default=COMMAND)
    parser.add_argument("--upstream", type=Path, help="use a prebuilt pinned upstream patchelf")
    parser.add_argument("--require-retirement", action="store_true",
                        help="require Nix to drop the unshared provider and, with --suffix-boundary, the 31-character case")
    parser.add_argument("--suffix-boundary", action="store_true",
                        help="also retain SONAME suffixes containing 32 or 31 of the provider hash characters")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--force-rpath",action="store_true",help="change the original RUNPATH into RPATH")
    modes.add_argument("--growth-broader",type=Path,help="compare direct and successive RUNPATH growth against this broader editor")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="nix-rpath-") as tmp:
        work = Path(tmp)
        if args.growth_broader:
            print(json.dumps(exercise(work,args.theory.resolve(),None,growth=args.growth_broader.resolve()),indent=2))
            sys.exit(0)
        cpp = args.upstream.resolve() if args.upstream else upstream(work)
        result = exercise(work,args.theory.resolve(),cpp,args.suffix_boundary,force=args.force_rpath)
        print(json.dumps(result, indent=2))
        if args.require_retirement:
            assert not result["cases"]["unshared"]["theory"]["references"], "Nix retained the unshared old RUNPATH provider"
            if args.suffix_boundary:
                assert not result["cases"]["hash31_suffix"]["theory"]["references"], "Nix retained the provider behind a 31-character SONAME suffix"
