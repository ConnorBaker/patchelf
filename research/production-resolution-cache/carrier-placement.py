"""Compare three representatives of one shared-carrier residual on a linked package."""
from pathlib import Path
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
replay = runpy.run_path(str(HERE/"residual-path.py"))
package = replay["PACKAGE"]
run = package["run"]


def exercise(shared, selected, lib, env):
    with TemporaryDirectory(prefix="elf-carrier-placement-") as scratch:
        d = Path(scratch)
        original, advanced, fixed, mixed = (d/(name+".so") for name in ["original","advanced","fixed","mixed"])
        raw = bytearray(shared.read_bytes())
        sh, stride, sections = package["sections"](raw)
        named = dict(package["fixture"]["sections"](bytes(raw)))[package["CACHE"].encode()]
        slot = sh + sections.index(named)*stride
        at, note = next((at,p) for at,p in package["rows"](raw) if p[0] == 4 and p[3] == named[3])
        start, address, physical, width, extent, alignment = note[2:]
        packet = bytes(raw[named[4]:named[4]+named[5]])
        size = len(packet)
        mapped_tail = raw[start+size:start+width]
        assert width == extent and mapped_tail.endswith(b"PKG\0keep") and raw[start:start+size] == packet
        # One original yields independent nominal and mapped residuals.
        raw.extend(bytes(-len(raw)%alignment))
        nominal = len(raw)
        nominal_tail = mapped_tail[:-1]+b"X"
        raw.extend(packet+nominal_tail)
        struct.pack_into("<Q",raw,at+8,nominal)
        key, register = runpy.run_path(str(HERE/"residual-nix.py"))["registrar"](d/"nix")
        location = packet.index(lib.parents[1].name[:32].encode())
        for site in [start,nominal,named[4]]:
            raw[site+location:site+location+len(key)] = key
        assert raw.count(key) == 3 and len(mapped_tail) <= location
        original.write_bytes(raw)
        for helper in ["observe","call"]:
            (d/helper).symlink_to(shared.parent/helper)
        version = run(d/"call",original).split()[0]
        build_id = package["observe"](original,lib,version)[2]
        assert register(original) and not register(original,admit=False)

        held = at+16  # p_vaddr immediately follows p_offset in this ELF64 header
        load, = [p for _,p in package["rows"](raw) if p[0] == 1 and p[2] <= held < p[2]+p[5]]
        held_va = load[3]+held-load[2]
        def readings(file):
            lines = run(shared.parent/"observe",file,hex(held_va-8),"8",hex(held_va),"8",hex(address),"1").splitlines()
            return tuple(int.from_bytes(bytes.fromhex(l.split()[-1].decode()),"little") for l in lines if l.startswith(b"fixed "))
        before = readings(original)
        assert before == (nominal,address,raw[start])
        controls = []
        for out, nominal_shift, mapped_shift in [(advanced,size,size),(fixed,0,0),(mixed,0,size)]:
            data = raw.copy()
            data[slot:slot+stride] = bytes(stride)
            data[named[4]:named[4]+size] = bytes(size)
            struct.pack_into("<QQQQQ",data,at+8,nominal+nominal_shift,address+mapped_shift,
                             physical+mapped_shift,len(nominal_tail),len(mapped_tail))
            for site,shift,tail in [(nominal,nominal_shift,nominal_tail),(start,mapped_shift,mapped_tail)]:
                data[site+shift:site+shift+len(tail)] = tail
                # One byte per dormant spelling suffices to withdraw this admitted target.
                data[site+location] ^= 1
            erased = d/(out.stem+"-erased.so")
            erased.write_bytes(data)
            run(selected,"--set-rpath","$ORIGIN/z","--output",out,erased)
            published = out.read_bytes()
            assert not register(out) and key not in published
            assert published[start:start+size] != bytes(size)
            restored = bytearray(published)
            for site in [nominal,start]:
                restored[site+location] = key[0]
            control = d/(out.stem+"-admitted.so")
            control.write_bytes(restored)
            controls.append(control)
            assert restored.count(key) == 2 and register(control) and not register(control,admit=False)
            actual = readings(out)
            assert actual == (nominal+nominal_shift,address+mapped_shift,raw[start] if mapped_shift else mapped_tail[0])
            # Exercise the new path with an actual local provider after moving the package.
            case = d/out.stem
            case.mkdir()
            for helper in ["observe","call"]:
                (case/helper).symlink_to(shared.parent/helper)
            replay["relocate"](case,out,selected,lib,version,build_id)
        generated = d/"derived.so"
        subprocess.run(["lean","--run",HERE/"CarrierPlacementCheck.lean",original,advanced,fixed,mixed,
                        str(held),str(start),generated,*controls],check=True,env=env)
        assert readings(generated) == readings(mixed)
        assert register(generated) and not register(generated, admit=False)
        case = d/"derived"
        case.mkdir()
        for helper in ["observe","call"]:
            (case/helper).symlink_to(shared.parent/helper)
        moved = d/"derived-path.so"
        run(selected,"--set-rpath","$ORIGIN/z","--output",moved,generated)
        replay["relocate"](case,moved,selected,lib,version,build_id)
        print("nominal-offset, mapped-address and packet subscribers",before,readings(advanced),readings(fixed),readings(mixed),
              "nominal/mapped tails",nominal_tail[-4:],mapped_tail[-4:],"registered",True,False,False,False)
