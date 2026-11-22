"""Exercise direct and transitive eligibility with identical edited DSOs and exported names."""
from hashlib import sha256
import ctypes
import gzip
import json
from pathlib import Path
import subprocess

from replay import HERE, call


def compare():
    data = json.loads(gzip.decompress((HERE.parent/"verified.json.gz").read_bytes()))
    prior = data["registered"]["all32-normal8"]
    target, = prior["references"]
    raw, = (Path(p) for p in prior["inputRefs"] if p != target)
    named = Path(prior["output"])
    assert raw.read_bytes() == named.read_bytes()
    assert sha256(raw.read_bytes()).hexdigest() == prior["sha256"]
    key = Path(target).name[:32]
    symbol = data["geometry"]["all32"]["export"]
    archives = []
    results = {}
    for origin, elf in [("raw", raw), ("registered", named)]:
        inherited = call("nix-store", "-q", "--references", elf).splitlines()
        assert (target in inherited) == (origin == "registered")
        for direct in [False, True]:
            options = ["--store","daemon","--eval-store","daemon","--option","sandbox","false",
                       "--option","substitute","false",HERE/"package.nix","--argstr","elf",elf,
                       "--argstr","target",target,"--argstr","key",key,"--argstr","shape","bare",
                       "--arg","enrolled",str(direct).lower()]
            drv = call("nix-instantiate", *options)
            required = call("nix-store", "-q", "--requisites", drv).splitlines()
            out = Path(call("nix-build", "--no-out-link", *options))
            refs = call("nix-store","-q","--references",out).splitlines()
            member = out/"lib.so"
            assert member.read_bytes() == named.read_bytes()
            assert getattr(ctypes.CDLL(str(member)),symbol)() == 42
            archive = subprocess.check_output(["nix-store", "--store", "daemon", "--dump", out])
            assert key.encode() in archive
            eligible = direct or target in inherited
            assert (target in required) == eligible and refs == ([target] if eligible else [])
            archives.append(archive)
            results[f"{origin}-{direct}"] = dict(drv=drv, output=str(out), source=str(elf),
                inputReferences=inherited, direct=direct, targetInClosure=eligible, registered=refs,
                functionResult=42, nar=sha256(archive).hexdigest())
    assert all(n == archives[0] for n in archives)
    return results


if __name__ == "__main__":
    print(json.dumps(compare(), indent=2, sort_keys=True))
