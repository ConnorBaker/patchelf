"""A runnable main with an additional empty or BSS-only program header."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory
from replay import interp

def exercise(editors):
    with TemporaryDirectory(prefix="interp-empty-") as tmp:
        root = Path(tmp)
        a, b = root/"loader-A", root/"loader-B"
        src, out = root/"original", root/"edited"
        subprocess.run(["cc",Path(__file__).with_name("lookup.c"),"-o",src,"-ldl",
                        "-Wl,--dynamic-linker="+str(a)],check=True)
        system = Path("/bin/true").read_bytes()
        _, pos, _, n = interp(system)
        loader = Path(system[pos:pos+n-1].decode()).resolve(strict=True)
        original = src.read_bytes()
        po = struct.unpack_from("<Q",original,32)[0]
        size, count = struct.unpack_from("<HH",original,54)
        rows = {i:struct.unpack_from("<II6Q",original,i) for i in range(po,po+size*count,size)}
        hdr, = [i for i,row in rows.items() if row[0]==0x6474e550]
        end = max(row[3]+row[6] for row in rows.values() if row[0]==1)
        address = (end+65535)//65536*65536
        records = []
        for mem in [0,1]:
            data = bytearray(original)
            struct.pack_into("<II6Q",data,hdr,1,6,1,address,address,0,mem,4096)
            src.write_bytes(data)
            a.symlink_to(loader)
            b.symlink_to(loader)
            assert subprocess.check_output([src,a,b],text=True).splitlines()==["loaded","absent"]
            a.unlink()
            for editor in editors:
                out.write_bytes(b"sentinel")
                out.chmod(0o755)
                edit = subprocess.run([editor,"--set-interpreter",b,"--output",out,src],capture_output=True)
                assert src.read_bytes()==data
                record = dict(editor=hashlib.sha256(editor.read_bytes()).hexdigest(),memSize=mem,
                              address=address,sourceLookup=["loaded","absent"],status=edit.returncode)
                if edit.returncode:
                    assert out.read_bytes()==b"sentinel"
                    record["diagnostic"]=edit.stderr.decode().strip()
                else:
                    b.symlink_to(loader)
                    record["editedLookup"]=subprocess.check_output([out,a,b],text=True).splitlines()
                    assert record["editedLookup"]==["absent","loaded"]
                records.append(record)
        return records

if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("editors",nargs="+",type=Path)
    print(json.dumps(exercise([p.resolve(strict=True) for p in parser.parse_args().editors]),indent=2))
