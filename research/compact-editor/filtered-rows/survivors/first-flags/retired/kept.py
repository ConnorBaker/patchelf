"""Compare fixed original addresses and ordinary package reads across retirement phases."""

import hashlib, json, os, shutil, stat, struct, subprocess, sys
from pathlib import Path

stage, cpp, joined, guarded, unrestricted = map(
    lambda s: Path(s).resolve(), sys.argv[1:]
)
os.chdir(stage)
env = dict(os.environ, LC_ALL="C")
for name in ("LD_AUDIT", "LD_LIBRARY_PATH", "LD_PRELOAD", "PATCHELF_DEBUG"):
    env.pop(name, None)
DROP = "libdiscard.so.1"
KEEP = "libanswer.so.1"
Z = "libz.so.1"
stamp = 1111111111000000000
file = Path("relocated/bin/observer.so")
lib = Path("relocated/lib")
src = Path("build/bin/engine.so").read_bytes()
cc = os.environ.get("CC", "cc")
sha = lambda b: hashlib.sha256(b).hexdigest()


def run(args):
    p = subprocess.run(args, env=env, text=True, capture_output=True)
    return dict(rc=p.returncode, stdout=p.stdout, stderr=p.stderr)


watch = Path("watch.c")
watch.write_text("""#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc,char **argv){
 if(argc!=6) return 1;
 void *h=dlopen(argv[1],RTLD_NOW|RTLD_LOCAL); if(!h){fprintf(stderr,"%s\\n",dlerror());return 3;}
 struct link_map *m; if(dlinfo(h,RTLD_DI_LINKMAP,&m)) return 4;
 unsigned long pos=strtoul(argv[2],0,10), pool=strtoul(argv[3],0,10), size=strtoul(argv[4],0,10);
 ElfW(Dyn) row; memcpy(&row,(void*)(m->l_addr+pos),sizeof(row));
 int (*answer)(void)=dlsym(h,"result"); if(!answer) return 5;
 printf("%d %lu %lu ",answer(),(unsigned long)row.d_tag,(unsigned long)row.d_un.d_val);
 for(unsigned long i=0;i<size;i++) printf("%02x",((unsigned char*)(m->l_addr+pool))[i]);
 unsigned long nrows=strtoul(argv[5],0,10)/sizeof(ElfW(Dyn)); unsigned long oldstr=0;
 for(unsigned long i=0;i<nrows;i++){
   ElfW(Dyn) next;memcpy(&next,(void*)(m->l_addr+pos+i*sizeof(next)),sizeof(next));
   if(next.d_tag==DT_NULL) break;
   if(next.d_tag==DT_STRTAB) oldstr=next.d_un.d_ptr;
 }
 if(!oldstr) return 6;
 unsigned long offset=oldstr>=m->l_addr?oldstr-m->l_addr:oldstr;
 printf(" %lu %s",offset,(char*)(m->l_addr+offset+row.d_un.d_val));
 putchar('\\n');return 0;
}
""")
assert run([cc, str(watch), "-ldl", "-o", "watch"])["rc"] == 0


def sections(data):
    q = lambda k: struct.unpack_from("<Q", data, k)[0]
    u = lambda k: struct.unpack_from("<I", data, k)[0]
    off = q(40)
    stride, n, names = struct.unpack_from("<HHH", data, 58)
    strings = q(off + stride * names + 24)
    m = {}
    for i in range(n):
        s = off + stride * i
        name = data[strings + u(s) :].split(b"\0", 1)[0].decode()
        m[name] = (q(s + 16), q(s + 24), q(s + 32))
    return m


def observations(start):
    data = file.read_bytes()
    orig = sections(start)
    now = sections(data)
    dyn, st = orig[".dynamic"], orig[".dynstr"]
    old_table = data[dyn[1] : dyn[1] + dyn[2]]
    old_pool = data[st[1] : st[1] + st[2]]
    d = run(["readelf", "-dW", file])["stdout"]
    ver = run(["readelf", "-VW", file])["stdout"]
    assert "File: " + KEEP in ver and "Name: ANSWER_1" in ver
    dir = run(["./watch", file, *map(str, (dyn[0], st[0], st[2], dyn[2]))])
    assert dir["rc"] == 0, (file, dir)
    res, tag, value, raw, oldstr, name = dir["stdout"].strip().split()
    assert res == "74"
    q = lambda f: sha(data[f[1] : f[1] + f[2]])
    retired = {
        n: {
            "address": list(a),
            "file_sha256": q(a),
            "all_zero": not any(data[a[1] : a[1] + a[2]]),
        }
        for n, a in orig.items()
        if n in [".dynamic", ".dynstr", ".note.nixos.ldcache"]
    }
    nowtag = struct.unpack_from("<QQ", data, now[".dynamic"][1])
    live = {
        "result": int(res),
        "original_row": [int(tag), int(value)],
        "original_pool": sha(bytes.fromhex(raw)),
        "old_table_strtab_offset": int(oldstr),
        "lookup_through_old_table": name,
    }
    assert live["original_row"] == list(struct.unpack_from("<QQ", old_table)) and live[
        "original_pool"
    ] == sha(old_pool)
    return dict(
        file_sha256=sha(data),
        mode=stat.S_IMODE(file.stat().st_mode),
        mtime_changed=file.stat().st_mtime_ns != stamp,
        original=retired,
        loaded=live,
        active={k: list(now[k]) for k in [".dynamic", ".dynstr"]},
        active_first=nowtag,
        has_cache=".note.nixos.ldcache" in now,
        needed=[
            l.rsplit("[", 1)[1].split("]", 1)[0]
            for l in d.splitlines()
            if "(NEEDED)" in l
        ],
        nodeflib="NODEFLIB" in d,
        path=next(
            l.rsplit("[", 1)[1].split("]", 1)[0]
            for l in d.splitlines()
            if "(RUNPATH)" in l
        ),
    )


flag = "--no-clobber-old-sections"
rem = ["--remove-needed", DROP]
ins = ["--no-default-lib"]
path = ["--set-rpath", "$ORIGIN/../lib:$ORIGIN/../extra"]
show = ["--print-needed"]
sysz = Path(run([cc, "-print-file-name=" + Z])["stdout"].strip()).resolve()
shutil.copy2(sysz, lib / Z)
measurements = {}
for cache in [False, True]:
    file.write_bytes(src)
    if cache:
        assert run([cpp, "--build-resolution-cache", file])["rc"] == 0
    source = file.read_bytes()
    orig = observations(source)
    for edit_path in [False, True]:
        prefix = path if edit_path else []
        cases = {}
        for who, exe in [
            ("cpp", cpp),
            ("joined", joined),
            ("guarded", guarded),
            ("unrestricted", unrestricted),
        ]:
            workflows = {
                "same": [[flag, *show, *prefix, *rem, *ins]],
                "split": ([[flag, *prefix]] if prefix else [])
                + [[*show, *rem], [flag, *ins]],
                "opposite": ([[flag, *prefix]] if prefix else [])
                + [[flag, *ins], [*show, *rem]],
            }
            results = {}
            for which, argvs in workflows.items():
                file.write_bytes(source)
                file.chmod(0o751)
                os.utime(file, ns=(stamp, stamp))
                snapshots = []
                for argv in argvs:
                    old = file.read_bytes()
                    mtime = file.stat().st_mtime_ns
                    result = run([exe, *argv, file])
                    v = observations(source)
                    snapshots.append(dict(argv=argv, process=result, state=v))
                    if result["rc"]:
                        assert (
                            file.read_bytes() == old
                            and file.stat().st_mtime_ns == mtime
                        )
                        break
                if not result["rc"]:
                    assert (
                        v["needed"] == [KEEP, Z]
                        and v["nodeflib"]
                        and not v["has_cache"]
                    )
                    assert v["path"] == (path[1] if edit_path else "$ORIGIN/../lib")
                    if which == "same":

                        def withdraw(name):
                            (lib / name).rename(lib / "withdrawn")
                            try:
                                return run([Path("build/load"), file])
                            finally:
                                (lib / "withdrawn").rename(lib / name)

                        checks = {k: withdraw(k) for k in [Z, DROP, KEEP]}
                        (lib / KEEP).rename(lib / "right-answer")
                        try:
                            shutil.copy2("build/other.so", lib / KEEP)
                            checks["wrong_version"] = run([Path("build/load"), file])
                        finally:
                            (lib / "right-answer").replace(lib / KEEP)
                        assert (
                            checks[DROP]["rc"] == 0 and checks[DROP]["stdout"] == "74\n"
                        )
                        assert all(
                            checks[k]["rc"] == 3 and k in checks[k]["stderr"]
                            for k in [KEEP, Z]
                        )
                        assert (
                            checks["wrong_version"]["rc"] == 3
                            and "ANSWER_1" in checks["wrong_version"]["stderr"]
                        )
                        snapshots[-1]["withdrawals"] = checks
                results[which] = snapshots
            cases[who] = results
        measurements[f"cache={int(cache)},path={int(edit_path)}"] = dict(
            source=orig, observations=cases
        )
(lib / Z).unlink()
for key, case in measurements.items():
    m = case["observations"]
    for who in ["cpp", "guarded", "unrestricted", "joined"]:
        combined = m[who]["same"][-1]
        forward = m[who]["split"][-1]
        reverse = m[who]["opposite"][-1]
        for part in [".dynamic", ".dynstr"]:
            assert (
                forward["state"]["original"][part]
                == m[who]["split"][-2]["state"]["original"][part]
            )
        expected = who in ["cpp", "unrestricted"] or (
            who == "guarded" and key != "cache=1,path=0"
        )
        assert (combined["process"]["rc"] == 0) == expected
        assert combined["process"]["stdout"] == "\n".join([DROP, KEEP, Z]) + "\n"
        assert forward["state"]["loaded"]["lookup_through_old_table"] == KEEP
        assert reverse["state"]["loaded"]["lookup_through_old_table"] == DROP
        if expected:
            assert combined["state"]["file_sha256"] == forward["state"]["file_sha256"]
            assert (
                combined["state"]["loaded"]["original_pool"]
                == m["cpp"]["same"][-1]["state"]["loaded"]["original_pool"]
            )
            if key.startswith("cache=1"):
                assert combined["state"]["original"][".note.nixos.ldcache"]["all_zero"]
print(
    json.dumps(
        dict(
            tools={
                k: sha(t.read_bytes())
                for k, t in [
                    ("cpp", cpp),
                    ("joined", joined),
                    ("guarded", guarded),
                    ("unrestricted", unrestricted),
                ]
            },
            platform=run(["uname", "-m"])["stdout"].strip(),
            libz=sha(sysz.read_bytes()),
            cases=measurements,
        ),
        indent=2,
    )
)
