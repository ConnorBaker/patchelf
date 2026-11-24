"""Exercise both quiet in-place publishers and their actual probe and write order."""
from pathlib import Path
import os
import shutil
import subprocess

def verify(g, source, lean_env):
    w, tool, cached = g["w"], g["current"], g["cached"]
    (w/"initialpath").write_text(g["original"]+"\n")
    needed = g["data"]["needed"]
    assert len(needed) == 4 and needed[0] == "libz.so.1"
    for i, (allowed, zlib) in enumerate(((g["glibc"],g["system"]),(g["libdir"],g["first"]))):
        file = w/f"end{i}"
        file.write_bytes(cached.read_bytes())
        short = w/f"short{i}"
        flags = ["--no-clobber-old-sections","--allowed-rpath-prefixes",allowed,"--shrink-rpath"]
        g["run"](tool,*flags,"--output",short,cached)
        flags.append("--build-resolution-cache")
        trace = w/"calls"
        action = g["run"]("strace","-qq","-f","-s","400","-e","trace=openat,faccessat","-o",trace,tool,*flags,file)
        assert not action.stdout and not action.stderr
        rows = trace.read_text().splitlines()
        pos = -1
        def called(path, syscall, arg):
            nonlocal pos
            indices = [j for j,row in enumerate(rows) if j > pos and syscall+"(AT_FDCWD, " in row
                       and '"'+str(path)+'", '+arg in row]
            assert indices, (syscall,path,arg)
            pos = indices[0]
            return "= -1 ENOENT" not in rows[pos]
        assert called(file,"openat","O_RDONLY")
        expected = [i == 1]+[i == 0]*3
        assert [called(Path(allowed)/lib,"openat","O_RDONLY") for lib in needed] == expected
        assert called(allowed,"faccessat","X_OK")
        assert not called(Path(allowed)/"glibc-hwcaps","faccessat","F_OK")
        assert [called(Path(allowed)/lib,"faccessat","R_OK") for lib in needed] == expected
        assert called(file,"openat","O_WRONLY")
        actual = g["observe"](file,zlib)
        entries, = actual["cache"]
        assert list(zip(entries[:-2:2],entries[1:-2:2],strict=True)) == sorted(
            (name,"="+str(Path(allowed)/name)) for name,keep in zip(needed,expected,strict=True) if keep)
        assert g["run"](tool,"--print-rpath",file).stdout == (allowed+"\n").encode()
        assert g["run"](tool,"--print-needed",file).stdout == g["needed"]
        print("quiet in-place",allowed,g["sha"](file.read_bytes()),actual["pixel"],actual["inflate"])
        if os.geteuid() != 0:
            readonly = w/"read-only.so"
            readonly.write_bytes(cached.read_bytes())
            readonly.chmod(0o444)
            try:
                err = g["run"](tool,*flags,readonly,check=False)
                assert err.returncode == 1 and not err.stdout and b"ermission denied" in err.stderr
                assert readonly.read_bytes() == cached.read_bytes()
            finally:
                readonly.chmod(0o644)
    shutil.copyfile(source,w/"CompoundCases.lean")
    subprocess.run(["lean","-DwarningAsError=true","CompoundCases.lean"],cwd=w,env=lean_env,check=True)
