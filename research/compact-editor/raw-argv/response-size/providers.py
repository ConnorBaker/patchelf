"""Exercise the ordinary SHRINK, positional and map file readers on GNU/Linux."""
from concurrent.futures import ThreadPoolExecutor
import errno
import os
import re
from pathlib import Path
import subprocess as sp
import sys
import tempfile
import time

store = Path(sys.argv[1]).resolve()
tools = dict(zip(("upstream", "previous", "reuse", "shared"), map(lambda x: Path(x).resolve(), sys.argv[2:]), strict=True))
env = dict(os.environ, LC_ALL="C")
for key in ("LD_LIBRARY_PATH","LD_PRELOAD","LD_AUDIT","PATCHELF_DEBUG"):
    env.pop(key,None)

def run(*args, **kwargs):
    return sp.run(args, env=env, capture_output=True, timeout=10, **kwargs)

def send(fifo, data):
    deadline = time.monotonic()+7
    while True:
        try:
            fd = os.open(fifo, os.O_WRONLY|os.O_NONBLOCK)
            break
        except OSError as error:
            if error.errno != errno.ENXIO or time.monotonic() >= deadline: raise
            time.sleep(.005)
    try:
        try: os.write(fd, data)
        except BrokenPipeError: pass
    finally: os.close(fd)

with tempfile.TemporaryDirectory() as tmp:
    root=Path(tmp)
    actual=store/"lib/libz.so.1"
    (root/"fallback").mkdir()
    (root/"z.c").write_text('const char *zlibVersion(void){return "fallback-61";}\n')
    (root/"pkg.c").write_text('extern const char *zlibVersion(void); const char *probe(void){return zlibVersion();}\n')
    (root/"ask.c").write_text('#define _GNU_SOURCE\n#include <dlfcn.h>\n#include <stdio.h>\nint main(int argc,char**argv){void*h=dlopen(argv[1],RTLD_NOW);if(!h){puts(dlerror());return 1;} const char*(*p)(void)=dlsym(h,"probe");Dl_info i;if(!p||!dladdr(dlsym(h,"zlibVersion"),&i))return 2;puts(p());puts(i.dli_fname);}\n')
    for args in [("-shared","-fPIC","-Wl,-soname,libz.so.1",root/"z.c","-o",root/"fallback/libz.so.1"),
                 (root/"ask.c","-ldl","-o",root/"ask"),
                 ("-shared","-fPIC",root/"pkg.c",f"-L{actual.parent}","-l:libz.so.1",
                  f"-Wl,-rpath,{actual.parent}","-o",root/"original.so")]:
        assert run("cc","-fuse-ld=bfd",*args).returncode==0
    src=root/"source.so"
    dest=root/"result.so"
    pref=root/("candidate-\udcff" if os.environ.get("RAW_PREFIX") else "candidate")
    pref.mkdir()
    entry=pref/"libz.so.1"
    header=actual.read_bytes()[:52]
    neat=lambda v: v.replace(os.fsencode(root), b"TEMP").replace(os.fsencode(store), b"STORE")
    needed=run(tools["upstream"],"--print-needed",root/"original.so")
    assert needed.stdout==b"libz.so.1\n"
    for case in ("installed","short","bad-magic","directory","denied","not-dir","sysfs","fifo","miss-short","miss-fifo"):
        prefixes=[pref, root/"fallback"]
        if case.startswith("miss-"): prefixes.insert(0,root/"absent")
        if case=="installed": prefixes[0]=actual.parent
        if case=="not-dir":
            f=root/"regular-prefix"
            f.touch(); prefixes[0]=f
        if case in ("short","miss-short"): entry.write_bytes(b"short")
        if case=="bad-magic": entry.write_bytes(b"x"*52)
        if case=="directory": entry.mkdir()
        if case=="denied": entry.write_bytes(header); entry.chmod(0)
        if case=="sysfs": entry.symlink_to("/sys/devices/system/cpu/online")
        if case in ("fifo","miss-fifo"): os.mkfifo(entry)
        path=os.pathsep.join(map(str,prefixes))
        assert run(tools["upstream"],"--set-rpath",path,"--output",src,root/"original.so").returncode==0
        if case=="installed":
            version,library = run(root/"ask",src).stdout.splitlines()
            assert version==b"1.3.1" and Path(os.fsdecode(library)).resolve()==actual.resolve()
        original_observation=old_observation=None
        for label,tool in tools.items():
            dest.write_bytes(b"sentinel")
            argv=(tool,"--print-rpath","--shrink-rpath","--output",dest,src)
            traced = label=="reuse" and case in ("installed","short","denied","directory") and not os.environ.get("RAW_PREFIX")
            if traced:
                log=root/"syscalls"
                argv=("strace","-f","-qq","-yy","-e","trace=openat,read,close,write","-o",log,*argv)
            if "fifo" in case:
                with ThreadPoolExecutor(1) as pool:
                    writer=pool.submit(send,entry,header)
                    result=run(*argv)
                    writer.result()
            else: result=run(*argv)
            assert result.stdout==os.fsencode(path)+b"\n", (case,label,result)
            if result.returncode:
                assert result.returncode==1 and dest.read_bytes()==b"sentinel"
                observation=neat(result.stderr.rstrip())
            else:
                final=run(tool,"--print-rpath",dest).stdout.rstrip()
                assert final in (os.fsencode(prefixes[-1]),os.fsencode(pref),os.fsencode(actual.parent)), final
                if "fifo" in case:
                    entry.unlink();entry.symlink_to(actual)
                try: provider=run(root/"ask",dest)
                finally:
                    if "fifo" in case:
                        entry.unlink();os.mkfifo(entry)
                assert provider.returncode==0,(case,label,provider)
                version,library = provider.stdout.splitlines()
                expected = actual if final!=os.fsencode(prefixes[-1]) else root/"fallback/libz.so.1"
                assert Path(os.fsdecode(library)).resolve()==expected.resolve() or (
                    "fifo" in case and library==os.fsencode(pref/"libz.so.1") and version==b"1.3.1"),(library,expected)
                observation=neat(final)+b" -> "+version
            signature=(result.returncode,result.stdout,result.stderr,observation)
            succeeds = (case=="installed" or
                        (label=="upstream" and case in ("miss-short","miss-fifo")) or
                        (label in ("previous","reuse") and case in ("fifo","miss-fifo")))
            assert (result.returncode==0)==succeeds, (case,label,signature)
            if label=="upstream": original_observation=signature
            if label=="shared" and not case.startswith("miss-"):
                renderer_differs = bool(os.environ.get("RAW_PREFIX")) and case in ("directory","denied","sysfs")
                assert (signature==original_observation) != renderer_differs, (case,signature,original_observation)
            if label=="previous": old_observation=signature
            if label=="reuse": assert signature==old_observation,(case,signature,old_observation)
            if traced:
                observed_path=actual if case=="installed" else entry
                path_label=os.fsencode(observed_path.resolve())
                label_fd=b"<"+path_label+b">"
                lines=[line.split(maxsplit=1)[1] for line in log.read_bytes().splitlines()]
                visits=[line for line in lines if label_fd in line and line.startswith(b"openat")]
                closes=[line for line in lines if label_fd in line and line.startswith(b"close(")]
                assert len(visits)==len(closes)==(0 if case=="denied" else 1),(case,visits,closes)
                if case=="denied":
                    assert any(b"EACCES" in line and os.fsencode(entry) in line for line in lines)
                if case in ("short","directory"):
                    first_close=lines.index(closes[0])
                    assert any(line.startswith(b"write(2") for line in lines[first_close+1:])
                print("fd",case,"opened",len(visits),"closed",len(closes))
            if os.environ.get("RAW_PREFIX"):
                # The earlier interface renders false-UTF-8 provider labels as an array.
                # Normalize the random temporary component only after comparing exact stderr.
                observation=re.sub(rb"#\[[\d,\s]+\]", b"<raw pathname byte array>", observation)
            print(case,label,result.returncode,observation)
        if entry.is_dir() and not entry.is_symlink(): entry.rmdir()
        else: entry.unlink(missing_ok=True)
    image=(root/"original.so").read_bytes()
    for label,tool in tools.items():
        piped=run(tool,"--print-needed","/dev/stdin",input=image)
        with open(root/"original.so","rb") as stdin:
            regular=run(tool,"--print-needed","/dev/stdin",stdin=stdin)
        assert regular.returncode==0 and regular.stdout==b"libz.so.1\n"
        if label=="upstream": assert piped.returncode==1 and b"ELF header" in piped.stderr
        else: assert piped.returncode==0 and piped.stdout==regular.stdout
        print("positional-pipe",label,piped.returncode,neat(piped.stdout or piped.stderr).strip())
        fifo=root/"map"
        os.mkfifo(fifo)
        with ThreadPoolExecutor(1) as pool:
            writer=pool.submit(send,fifo,b"probe renamed\n")
            result=run(tool,"--rename-dynamic-symbols",fifo,"--output",dest,root/"original.so")
            writer.result()
        fifo.unlink()
        assert result.returncode==0 and b" renamed\n" in run("nm","-D",dest).stdout
        print("map-fifo",label,"renamed")
