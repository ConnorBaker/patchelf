"""Read a leading-cache retirement independently through ELF, dl_iterate_phdr and Nix."""
import argparse
import os
from pathlib import Path
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
dedicated = runpy.run_path(str(HERE/"dedicated-package.py"))
package = dedicated["PACKAGE"]
run = package["run"]
move_object = runpy.run_path(str(HERE/"dedicated-subscriber.py"))["move_object"]
lib = package["fixture"]["NIX"]/"libz.so.1"


def carriers(data):
    return [data[p[2]:p[2]+p[5]] for _,p in package["rows"](data) if p[0] == 4]


def live(file, helper):
    return [bytes.fromhex(line.split(b" ",3)[3].decode()) for line in run(helper,file).splitlines()
            if line.startswith(b"segment 4 ")]


def bindings(data):
    data = bytes(data)
    named = dict(package["fixture"]["sections"](data))[package["CACHE"].encode()]
    rows = package["rows"](data)
    (slot,ph), = [(at,p) for at,p in rows if p[0] == 4 and p[3] == named[3]]
    mapped, = [p[2]+ph[3]-p[3] for _,p in rows if p[0] == 1 and
               p[3] <= ph[3] and ph[3]+ph[5] <= p[3]+p[5]]
    return named,slot,ph,mapped


def copied_nominal(src):
    data = bytearray(src.read_bytes())
    _,slot,ph,_ = bindings(data)
    old = data[ph[2]:ph[2]+ph[5]]
    assert old.endswith(b"PKG\0keep")
    data.extend(bytes(-len(data)%max(4,ph[7])))
    struct.pack_into("<Q",data,slot+8,len(data))
    data.extend(old[:-1]+b"n")
    copy = src.with_name("shared-nominal.so")
    copy.write_bytes(data)
    return copy


def marked(src, key, extra):
    old_hash = lib.parents[1].name[:32].encode()
    data = bytearray(src.read_bytes())
    named,_,ph,mapped = bindings(data)
    packet = data[named[4]:named[4]+named[5]]
    assert packet.count(old_hash) == 1 and key not in data
    origins = {named[4],ph[2],mapped}
    for off in origins:
        assert data[off:off+len(packet)] == packet
        i = off + packet.index(old_hash)
        data[i:i+len(key)] = key
    if extra:
        data.extend(key)
    return data, origins


def case_dir(root, label):
    case = root/label
    case.mkdir()
    for name in ["call","observe"]:
        (case/name).symlink_to(root/name)
    return case


def check_driver(src, mode, policy, env, pos=None):
    erased = src.with_suffix(".erased.so")
    final = src.with_suffix(".final.so")
    extra = [] if pos is None else [str(pos)]
    subprocess.run(["lean","--run",HERE/"SharedPackageCheck.lean",src,erased,final,mode,policy,*extra],env=env,check=True)
    expected = "accept" if mode in ["accept","fallback"] else "refuse"
    subprocess.run(["lean","--run",HERE/"SharedPathSuccessCheck.lean",src,policy,expected,*extra],env=env,check=True)
    return erased,final


def run_cases(root, tool, shared, env):
    version,provider = run(root/"call",shared).split()
    assert provider == os.fsencode(lib)
    ident = bytes.fromhex(run("readelf","-n",shared).split(b"Build ID: ")[1].split()[0].decode())
    key,register = runpy.run_path(str(HERE/"residual-nix.py"))["registrar"](root/"registration")
    variants = [shared,copied_nominal(shared)]
    for original, extra in [(variant,False) for variant in variants] + [(variants[1],True)]:
        data,sites = marked(original,key,extra)
        case = case_dir(root,original.stem+("-eof" if extra else "-packages"))
        src = case/"source.so"
        src.write_bytes(data)
        named,_,_,_ = bindings(data)
        size = named[5]
        packet = data[named[4]:named[4]+size]
        nominal = carriers(data)
        runtime = live(src,root/"observe")
        assert len(nominal) == len(runtime) == 2 and nominal[1] == runtime[1]
        assert nominal[0] == packet+runtime[0][size:-1]+(b"n" if original == variants[1] else b"p")
        assert runtime[0] == packet+struct.pack("<III",4,4,17)+b"PKG\0keep"
        assert register(src) and not register(src,admit=False)
        for policy in ["named","elected"]:
            out_dir = case_dir(case,policy)
            inp = out_dir/"input.so"
            inp.write_bytes(data)
            erased,out = check_driver(inp,"accept",policy,env)
            for edited in [erased,out]:
                assert carriers(edited.read_bytes()) == [nominal[0][size:],nominal[1]]
                assert live(edited,root/"observe") == [runtime[0][size:],runtime[1]]
                assert package["named"](edited,package["CACHE"]) is None
                assert package["named"](edited,package["BUILD_ID"]) == nominal[1]
            final = out.read_bytes()
            for site in sites:
                cleared = policy == "elected" or site == named[4]
                assert final[site:site+size] == (bytes(size) if cleared else packet)
            expected_refs = int(extra) + (len(sites)-1 if policy == "named" else 0)
            assert final.count(key) == expected_refs
            assert register(out) == bool(expected_refs) and not register(out,admit=False)
            dedicated["PATH_REPLAY"]["relocate"](out_dir,out,tool,lib,version,ident)
            assert inp.read_bytes() == data
            print(original.name,policy,"EOF",extra,"sites",sorted(sites),"eligible",bool(expected_refs),
                  "nominal",nominal[0][-4:],"live",runtime[0][-4:],"moved",version.decode(),flush=True)
    return variants[1]


def subscriber_cases(root,original,env):
    data = original.read_bytes()
    _,_,ph,mapped = bindings(data)
    frame_size = len(package["named"](original,package["CACHE"]))
    # Offset 12 is the nonzero first owner character, 18 its zero padding.
    for field,declared in [(12,True),(18,True),(frame_size,True),(12,False)]:
        want = data[mapped+field]
        assert (field == 18) == (want == 0)
        kind = "object" if declared else "untyped"
        src = root/f"shared-{kind}-{field}.so"
        src.write_bytes(move_object(data,ph[3]+field,declared))
        call = lambda so: int(run(root/"call",so,"declared").strip())
        assert call(src) == want
        for policy in ["named","elected"]:
            cleared = field == 12 and policy == "elected"
            veto = declared and cleared
            erased,out = check_driver(src,"refuse" if veto else "accept",policy,env)
            if veto:
                assert not erased.exists() and not out.exists()
            else:
                assert call(erased) == call(out) == (0 if cleared else want)
                erased.unlink()
                out.unlink()
            print(src.name,policy,"read",want,"refused" if veto else (0 if cleared else want),flush=True)


def cross_stage(root, original, env):
    data = original.read_bytes()
    sections = package["sections"](data)[2]
    dyn, = [s for s in sections if s[1] == 6]
    strings = sections[dyn[6]]
    pool = data[strings[4]:strings[4]+strings[5]]
    path = os.fsencode(lib.parent)+b"\0"
    assert pool.count(path) == 1
    start = strings[4]+pool.index(path)
    assert data[start] == ord("/") and data[start-2] and data[start+len(path)-1] == 0
    # Use the preceding nonzero spelling byte as an independent retained value.
    for pos, mode in [(start,"fit-veto"),(start-2,"accept"),(start+len(path)-1,"accept")]:
        src = root/f"shared-cross-stage-{pos}.so"
        src.write_bytes(data)
        erased,out = check_driver(src,mode,"elected",env,pos)
        assert erased.read_bytes()[pos] == data[pos]
        if mode == "accept":
            assert out.read_bytes()[pos] == data[pos]
        else:
            assert not out.exists()
        print("cross-stage",pos,data[pos],mode,flush=True)


def incompatible(root, original, shared, env):
    data = bytearray(original.read_bytes())
    _,_,ph,_ = bindings(data)
    struct.pack_into("<I",data,ph[2]+8,17)
    src = root/"shared-foreign-type.so"
    src.write_bytes(data)
    assert live(src,root/"observe") == live(original,root/"observe") and run(root/"call",src) == run(root/"call",original)
    subprocess.run(["lean","--run",HERE/"WidthCase.lean",src,shared,"124","20"],env=env,check=True)
    for policy in ["named","elected"]:
        erased,out = check_driver(src,"refuse",policy,env)
        assert not erased.exists() and not out.exists()


def exercise(root, pinned, tool, env):
    package["compare"](root,pinned,pinned,lib)
    (_,_,shared),_ = dedicated["sources"](root)
    independent = run_cases(root,tool,shared,env)
    _,slot,_,_ = bindings(shared.read_bytes())
    fixed = case_dir(root,"fixed-offset")/"source.so"
    fixed.write_bytes(shared.read_bytes())
    erased,out = check_driver(fixed,"fallback","named",env,slot+8)
    nominal = carriers(fixed.read_bytes())
    for image in [erased,out]:
        assert carriers(image.read_bytes()) == live(image,root/"observe") == [nominal[0][-20:],nominal[1]]
        assert image.read_bytes()[slot+8] == fixed.read_bytes()[slot+8]
    erased.unlink()
    out.unlink()
    erased,out = check_driver(fixed,"refuse","elected",env,slot+8)
    assert not erased.exists() and not out.exists()
    subscriber_cases(root,independent,env)
    incompatible(root,independent,shared,env)
    cross_stage(root,independent,env)
    runpy.run_path(str(HERE/"path-choice.py"))["exercise"](root,shared,tool,env,globals())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pinned",type=Path)
    parser.add_argument("selected",type=Path)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="elf-shared-package-") as temp:
        scratch = Path(temp)
        replay = runpy.run_path(str(HERE/"replay-build.py"))
        env = replay["environment"](scratch)
        replay["build"](scratch,env,[HERE/"WidthCase.lean",HERE/"SharedPackageCheck.lean",HERE/"SharedPathSuccessCheck.lean",HERE/"JointPathCheck.lean"])
        exercise(scratch,args.pinned.resolve(),args.selected.resolve(),env)
        measure = runpy.run_path(str(HERE/"measure-construction.py"))["measure"]
        print(measure(scratch,env,["SharedRealization","SharedPath","SharedPathSuccess"]))
