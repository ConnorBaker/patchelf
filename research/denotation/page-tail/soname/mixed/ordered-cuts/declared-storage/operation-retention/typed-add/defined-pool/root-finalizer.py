"""Trace the relocated Nix libgcc_s process and ablate the two registered trees."""
import errno
import hashlib
import json
import os
from pathlib import Path
import pty
import re
import signal
import struct
import subprocess
import tarfile
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
OBJECTS = 0x30118
FRAMES = 0x30130


def terminal(client, env):
    reader, writer = pty.openpty()
    try:
        child = subprocess.Popen([client], stdout=writer, stderr=writer, env=env, cwd=client.parent)
    finally:
        os.close(writer)
    output = bytearray()
    try:
        while chunk := os.read(reader, 4096):
            output.extend(chunk)
    except OSError as error:
        if error.errno != errno.EIO:
            raise
    finally:
        os.close(reader)
    lines = output.decode().splitlines()
    assert lines == ["143", str(client.parent/"../lib/libgcc_s.so.1")], lines
    return child.wait()


def file_offset(data, va, count):
    phoff, = struct.unpack_from("<Q", data, 32)
    entsize, num = struct.unpack_from("<HH", data, 54)
    positions = []
    for i in range(num):
        tag, _, offset, address, _, size, _, _ = struct.unpack_from("<IIQQQQQQ", data, phoff+i*entsize)
        if tag == 1 and address <= va and va+count <= address+size:
            positions.append(offset+va-address)
    assert len(positions) == 1
    return positions[0]


def run(tmp):
    assert os.uname().machine == "aarch64" and os.sysconf("SC_PAGE_SIZE") == 4096
    with tarfile.open(HERE/"subjects.tar.xz") as archive:
        files = {key: archive.extractfile("12/"+name).read()
                 for key, name in [("original","src"),("selected","selected"),
                                   ("upstream","upstream"),("trial","candidate")]}
    facts = json.loads((HERE/"root-replay.json").read_text())["files"]
    assert all(hashlib.sha256(data).hexdigest() == facts[key]["sha256"] for key,data in files.items())
    before, after = tmp/"before", tmp/"after"
    for sub in ["bin","lib"]:
        (before/sub).mkdir(parents=True)
    base = before/"lib/libgcc_s.so.1"
    base.write_bytes(files["original"])
    subprocess.run(["cc","-DGCC",HERE/"role-client.c","-o",before/"bin/client",
                    "-Wl,--no-as-needed",base,"-Wl,-rpath,$ORIGIN/../lib","-ldl"],check=True)
    before.rename(after)
    client, base = after/"bin/client", after/"lib/libgcc_s.so.1"
    env = os.environ.copy()
    env.pop("LD_LIBRARY_PATH", None)
    assert re.search(r"\bbl\s+\w+ <__divti3@plt>", subprocess.check_output(
        ["objdump","-d","--disassemble=main",client],text=True))
    run_status = {}
    for key,data in files.items():
        base.write_bytes(data)
        run_status[key] = terminal(client,env)
    assert run_status == {"original":0,"selected":-signal.SIGBUS,"upstream":0,"trial":0}
    base.write_bytes(files["selected"])
    commands = ["set breakpoint pending on","break release_registered_frames","run",
                "x/3gx &registered_objects","x/3gx &registered_frames","continue",
                "x/i $pc","p $_siginfo._sifields._sigfault.si_addr","bt 7"]
    trace = subprocess.check_output(["gdb","-q","-nx","-nh","-batch","-iex","set auto-load off",
        "-iex","set debuginfod enabled off",*[a for cmd in commands for a in ["-ex",cmd]],
        "--args",client],env=env,cwd=tmp,text=True,stderr=subprocess.STDOUT)
    for needed in ["received signal SIGBUS","version_lock_lock_exclusive+16","btree_release_tree_recursively",
                   "btree_destroy","release_registered_frames","_dl_fini","0xc00020000003d"]:
        assert needed in trace, trace
    names = subprocess.check_output(["nm","-n",base],text=True)
    for symbol in ["frame_downheap","fde_unencoded_extract"]:
        assert re.search(r"\b"+symbol+"$",names,re.M)
    original_file = files["selected"]
    ranges = {"frames": [(FRAMES,16)],"objects": [(OBJECTS,16)],
              "firstWords": [(FRAMES,8),(OBJECTS,8)],"both": [(FRAMES,16),(OBJECTS,16)],
              "neighbors": [(OBJECTS-8,8),(FRAMES+24,8)]}
    outcomes = {}
    for name,writes in ranges.items():
        modified = bytearray(original_file)
        for va,n in writes:
            start = file_offset(modified,va,n)
            modified[start:start+n] = bytes(n)
        base.write_bytes(modified)
        outcomes[name] = terminal(client,env)
        if name == "both":
            old = subprocess.check_output(["nm","-n",base],text=True)
            assert not re.search(r'\b(frame_downheap|fde_unencoded_extract)$',old,re.M)
    assert outcomes == {"frames":-signal.SIGSEGV,"objects":-signal.SIGBUS,"firstWords":-signal.SIGSEGV,
                        "both":0,"neighbors":-signal.SIGBUS}
    return dict(lineBuffered="143 and relocated provider printed in every case",exit=run_status,
                selectedFault="SIGBUS in version_lock_lock_exclusive+16 during _dl_fini",
                selectedBadPointer="0xc00020000003d",zeroedSelectedFields=outcomes)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="patchelf-libgcc-shutdown-") as stage:
        print(json.dumps(run(Path(stage)),indent=2))
