"""Exercise the complete versioned symbol clients and distinguish a numeric fixed point."""

import hashlib, json, os, random, statistics, struct, sys, time
from pathlib import Path
from subprocess import run as call

base, trial, shared, cpp, tests, work = [Path(a).resolve() for a in sys.argv[1:]]
sys.path.insert(0, str(tests))
import comparison, rename, package_options

work.mkdir()


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


exes = {"base": base, "factored": trial, "shared": shared}
result = {
    "tools": {n: sha(p) for n, p in dict(exes, cpp=cpp).items()},
    "programs": {},
    "actions": {},
}
for n, p in exes.items():
    wd = work / n
    wd.mkdir()
    (wd / "clear").mkdir()
    seen = []

    def checked(argv, **kw):
        r = comparison.run(argv, **kw)
        if argv[0] == p:
            seen.append(
                [*[str(a).replace(str(wd), "WORK") for a in argv[1:]], r.returncode]
            )
        return r

    rename.check(cpp, p, wd, comparison.library, comparison.sections, checked)
    package_options.versions(
        cpp, p, wd / "clear", comparison.library, comparison.sections, checked
    )
    result["programs"][n] = seen
assert len({json.dumps(a) for a in result["programs"].values()}) == 1
wd = work / "base/versioned-symbols"
src = wd / "gnu.so"
mapfile = work / "renames"
mapfile.write_text("vapi fresh_package_export\n")
out = work / "out.so"
operations = {
    "rename": ["--rename-dynamic-symbols", mapfile],
    "changed-clear": ["--clear-symbol-version", "vapi"],
    "fixed-clear": ["--clear-symbol-version", "unmatched_name"],
}
for tag, argv in operations.items():
    durations = {k: [] for k in exes}
    outputs = {}
    rng = random.Random(1937)
    for rep in range(24):
        order = list(exes)
        rng.shuffle(order)
        for k in order:
            t = time.perf_counter_ns()
            v = call([exes[k], *argv, "--output", out, src], capture_output=True)
            dt = time.perf_counter_ns() - t
            assert v.returncode == 0 and not v.stdout and not v.stderr
            digest = sha(out)
            assert outputs.setdefault(k, digest) == digest
            if rep >= 3:
                durations[k].append(dt)
    assert len(set(outputs.values())) == 1
    result["actions"][tag] = dict(
        input_sha256=sha(src),
        outputs=outputs,
        median_ns={n: int(statistics.median(ds)) for n, ds in durations.items()},
        samples_ns=durations,
    )
# Run a real GNU library with duplicate flags. The public proposal for numeric rows is
# fixed before the write, but the consumer runs with the *last* row's policy.
d = work / "numeric"
d.mkdir()
(d / "private").mkdir()
priv = d / "private/libz.so.1"
comparison.library(
    priv,
    'const char *zlibVersion(void){return "private-provider";}',
    "-Wl,-soname,libz.so.1",
)
numeric = d / "flags.so"
comparison.library(
    numeric,
    "extern const char *zlibVersion(void); const char *answer(void){return zlibVersion();}",
    "-Wl,-z,now,--spare-dynamic-tags=3,--no-as-needed",
    "-L" + str(priv.parent),
    "-l:libz.so.1",
)
probe = d / "lookup"
comparison.run(
    ["cc", "-x", "c", "-", "-ldl", "-o", probe],
    data=r"""
#include <dlfcn.h>
#include <stdio.h>
int main(int argc,char **argv){if(argc!=2)return 1; void *h=dlopen(argv[1],RTLD_NOW);
 if(!h){puts(dlerror());return 2;} const char *(*f)(void)=dlsym(h,"answer");if(!f)return 3;puts(f());}
""",
)
opaque = bytearray(numeric.read_bytes())
dyn = next(s for s in comparison.sections(opaque)[2] if s[1] == 6)
ids = list(range(dyn[4], dyn[4] + dyn[5], dyn[9]))
off = next(i for i in ids if struct.unpack_from("<Q", opaque, i)[0] == 0x6FFFFFFB)
end = next(i for i in ids if struct.unpack_from("<Q", opaque, i)[0] == 0)
struct.pack_into("<Q", opaque, off + 8, 2049)
struct.pack_into("<QQ", opaque, end, 0x6FFFFFFB, 0)
numeric.write_bytes(opaque)
env = {k: v for k, v in os.environ.items() if not k.startswith("LD_")}
system = comparison.run([probe, numeric], env=env).stdout.strip()
explicit = comparison.run(
    [probe, numeric], env=dict(env, LD_LIBRARY_PATH=str(priv.parent))
).stdout.strip()
assert system.startswith("1.") and explicit == "private-provider"
refusals = {}
for name, exe in exes.items():
    out.write_bytes(b"sentinel")
    mtime = 135792468
    os.utime(out, ns=(mtime, mtime))
    v = call([exe, "--no-default-lib", "--output", out, numeric], capture_output=True)
    assert v.returncode != 0 and b"effective last FLAGS_1" in v.stderr
    assert out.read_bytes() == b"sentinel" and out.stat().st_mtime_ns == mtime
    refusals[name] = v.stderr.decode().strip()
result["numeric_control"] = dict(
    sha256=sha(numeric),
    original_FLAGS_1=[2049, 0],
    pure_flag_words=[2049 | 2048, 0],
    system_lookup=system,
    explicit_lookup=explicit,
    refusals=refusals,
)
print(json.dumps(result, sort_keys=True))
