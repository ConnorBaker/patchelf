"""Compare actual positive GNU candidates on the two loader-elected provider copies."""
import argparse
import ast
import ctypes as c
import hashlib
import json
import os
import re
import tempfile
from pathlib import Path
import shutil
import struct
import subprocess

CASES = [
    ("bluetooth-sendto", "libgnome-bluetooth-3.0.so.13", "bluetooth_client_get_devices", None,
     "2555a1a335cb6d3bac6b0c71ed444958171f4c080e4cef784f326ea90c51f7f6", 228),
    ("apt", "libapt-private.so.0.0", "_Z11InitSignalsv", "APTPRIVATE_0.0",
     "2b7844823f2efd1e4bac6fe66d009bd6ecd1b0046b3278ad4ce41938dc28cea2", 462),
]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def symbol(path, name):
    data = subprocess.check_output(["readelf", "-W", "--dyn-syms", path], text=True, env={"LC_ALL":"C","PATH":os.defpath})
    item, = [l.split() for l in data.splitlines() if len(l.split()) >= 8 and l.split()[7].split("@")[0] == name]
    body = path.read_bytes()
    h = struct.unpack_from("<16sHHIQQQIHHHHHH",body)
    sections = [struct.unpack_from("<IIQQQQIIQQ",body,h[6]+i*h[11]) for i in range(h[12])]
    ver, = [s for s in sections if s[1] == 0x6fffffff]
    index = int(item[0][:-1])
    assert (index+1)*2 <= ver[5]
    return {"ordinal":index, "value":int(item[1],16), "size":int(item[2]), "type":item[3],
            "binding":item[4], "visibility":item[5],"section":item[6],"versioned_name":item[7],
            "versym":struct.unpack_from("<H",body,ver[4]+2*index)[0]}


class DlInfo(c.Structure):
    _fields_ = [("file",c.c_char_p),("base",c.c_void_p),("name",c.c_char_p),("address",c.c_void_p)]


def glibc(path, name, version):
    api = c.CDLL(None)
    lib = c.CDLL(str(path.resolve()), mode=os.RTLD_NOW | os.RTLD_LOCAL)
    api.dlsym.argtypes = [c.c_void_p,c.c_char_p]
    api.dlsym.restype = c.c_void_p
    api.dlvsym.argtypes = [c.c_void_p,c.c_char_p,c.c_char_p]
    api.dlvsym.restype = c.c_void_p
    api.dladdr.argtypes = [c.c_void_p,c.POINTER(DlInfo)]
    address = api.dlsym(lib._handle,name.encode())
    info = DlInfo()
    assert address and api.dladdr(address,c.byref(info)) and info.address == address
    same_file = path.samefile(os.fsdecode(info.file))
    assert same_file and info.name.decode() == name
    assert api.dlsym(lib._handle,(name+"_missing_cross_writer_control").encode()) is None
    result = {"defining_file_is_requested_inode":same_file, "reported_name":info.name.decode(),
              "offset_from_loaded_base":address-info.base,"missing_name_returns_null":True}
    if version:
        assert api.dlvsym(lib._handle,name.encode(),version.encode()) == address
        assert api.dlvsym(lib._handle,name.encode(),b"ABSENT_VERSION_CROSS_WRITER_CONTROL") is None
        result.update(matching_version_returns_same_address=True,wrong_version_returns_null=True)
    return result


def binding(loader, program, provider, name, version, apt):
    with tempfile.TemporaryDirectory() as home:
        env = {"PATH":"/usr/bin:/bin","LC_ALL":"C","HOME":home,"XDG_CONFIG_HOME":home,
               "XDG_CACHE_HOME":home,"LD_BIND_NOW":"1","LD_DEBUG":"bindings"}
        proc = subprocess.run([loader,program,"--version" if apt else "--help"],env=env,
                              text=True,capture_output=True,timeout=15)
    pattern = re.compile(r"binding file (.*?) \[0\] to (.*?) \[0\]: normal symbol `"+re.escape(name)+r"'(.*)$")
    rows = [m for line in proc.stderr.splitlines() if (m:=pattern.search(line)) and program.samefile(m[1])]
    hit, = rows
    assert provider.samefile(hit[2])
    assert hit[3] == (" ["+version+"]" if version else "")
    assert proc.returncode == (0 if apt else 1)
    return {"bind_now":True,"exit":proc.returncode,"binding":hit[0],"provider_inode_matches":True,
            "program_sha256":sha(program)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ["lake","mathlib","imports","system-libs","bin-dir","bluetooth-private","apt-private","bluetooth-edited","apt-edited","loader","out"]:
        parser.add_argument("--"+key, type=Path, required=True)
    a = parser.parse_args()
    client = Path(__file__).with_name("Provider.lean").resolve()
    result = {"client_sha256":sha(client),"readelf_sha256":sha(Path(shutil.which("readelf"))),"loader_sha256":sha(a.loader),"providers":{}}
    for program,soname,name,version,digest,index in CASES:
        source = a.bin_dir/program
        paths = [a.system_libs/soname,a.apt_private if program=="apt" else a.bluetooth_private]
        assert not paths[0].samefile(paths[1]) and all(sha(p)==digest for p in paths)
        imported = symbol(source,name)
        assert imported["section"] == "UND"
        if version:
            assert imported["versioned_name"] == name+"@"+version
        env = {k:os.environ[k] for k in ("HOME","PATH","TMPDIR","ELAN_HOME") if k in os.environ}
        env.update(LC_ALL="C",LEAN_PATH=str(a.imports.resolve()))
        run = subprocess.run([a.lake.resolve(),"env","lean","-DmaxHeartbeats=200000","--run",client,name,*paths],
                             cwd=a.mathlib,env=env,text=True,capture_output=True,check=True)
        assert run.stderr == ""
        rows = [l.split("\t") for l in run.stdout.splitlines()]
        assert len(rows)==6
        outputs = {}
        for i,(role,path) in enumerate(zip(("system","private"),paths)):
            marked,row,checked = rows[i*3:i*3+3]
            assert marked == ["file",str(path)] and checked == ["checked.index",str(index)] and row[:2] == ["row",str(index)]
            assert bytes(ast.literal_eval(row[2])).decode() == name
            raw = bytes(ast.literal_eval(row[3]))
            section = ast.literal_eval(row[4])
            recovered = symbol(path,name)
            actual = glibc(path,name,version)
            assert recovered["versioned_name"] == (name+"@@"+version if version else name)
            assert index == recovered["ordinal"] and recovered["value"] == actual["offset_from_loaded_base"]
            assert (raw[:2],int.from_bytes(raw[2:10],"little"),int.from_bytes(raw[10:],"little")) == (b"\x12\0",recovered["value"],recovered["size"])
            outputs[role] = {"gnu_query_index":index,"checked_query_index":index,"resolved_section_role":section,
                             "resolved_nonindex_bytes":raw.hex(),"symbol":recovered,"glibc":actual}
        assert outputs["system"]==outputs["private"]
        programs = [source,a.apt_edited if program=="apt" else a.bluetooth_edited]
        traces = {role:binding(a.loader,exe,lib,name,version,program=="apt")
                  for role,exe,lib in zip(("system","private"),programs,paths)}
        result["providers"][program] = {"source_sha256":sha(source),"import":imported,"soname":soname,"provider_sha256":digest,
                                         "distinct_inodes":True,"copies":outputs,"loader_bindings":traces}
    with a.out.open("x") as file:
        json.dump(result,file,indent=2)
        file.write("\n")


if __name__ == "__main__":
    main()
