"""Replay two linked ELF packages on an ordinary reference and its assignment-reader candidate."""
import argparse
import gzip
import hashlib
from importlib.metadata import version
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p/"editor/Main.lean").is_file())
FIXTURE = ROOT/"research/compact-editor/raw-provider/nix-fixup/multiple/release-matrix/name-ae6211e82/auditwheel"
sys.path.insert(0, str(ROOT/"editor/tests"))
import comparison
from named_paths import independent_pool


def sha(file):
    return hashlib.file_digest(file.open("rb"), "sha256").hexdigest()


def edit(native, original, dest, argv):
    dest.write_bytes(b"existing destination")
    p = subprocess.run([native, *argv, "--output", dest, original], capture_output=True, text=True)
    if p.returncode:
        assert dest.read_bytes() == b"existing destination"
    return dict(exit=p.returncode, stdout=p.stdout, stderr=p.stderr, published=sha(dest))


def split(work, tools):
    comparison.libraries(work)
    original = (work/"original").read_bytes()
    pool, _, _ = comparison.dynamic(original)
    named = pool.replace(b"libguest.so", b"libquery.so")
    source, out = work/"split.so", work/"output.so"
    target = "libfuture-owner.so"
    probe = "import ctypes,sys; ctypes.CDLL(sys.argv[1]); print(ctypes.CDLL(sys.argv[2]).call())"
    def consumer(provider, filename):
        client = work/filename
        comparison.library(client, "extern int observe(void); int call(void){return observe();}", str(provider))
        needed, *_ = comparison.readelf(client)
        return [needed, subprocess.check_output([sys.executable, "-c", probe, provider, client], text=True).strip()]
    result = {}
    for spelling in (target, "x"+target[1:]):
        source.write_bytes(independent_pool(original, named+spelling.encode()+b"\0", comparison.sections))
        before = consumer(source, "initial.so")
        assert before == [["libguest.so"], "17"]
        row = {"source":sha(source), "old_consumer":before}
        for subject, native in tools.items():
            checks = []
            for flags in ([], ["--print-soname"]):
                got = edit(native, source, out, [*flags, "--set-soname", target])
                assert got["stdout"] == ("libquery.so\n" if flags else "")
                assert (got["exit"] == 0) == (spelling == target)
                if not got["exit"]:
                    got["new_consumer"] = consumer(out, "linked.so")
                    assert got["new_consumer"] == [[target], "17"]
                checks.append(got)
            assert checks[0]["published"] == checks[1]["published"]
            row[subject] = checks
        assert row["preview"] == row["candidate"]
        result[spelling] = dict(source=row["source"], old_consumer=before, shared=row["preview"])
    return result


def wheel(work, tools, prior):
    kit = runpy.run_path(str(FIXTURE/"replay.py"))
    archive, donor = kit["PACKAGE"]["make"](work, False, True)
    engine = work/"engine.so"
    assert sha(engine) == prior["source_engine"] and sha(donor/kit["OLD"]) == prior["source_provider"]
    name = prior["library_name"]
    wrong = work/"wrong.so"
    version_map = work/"wrong.map"
    version_map.write_text("RELOC_2 { global: relocanswer; local: *; };")
    subprocess.run(["cc", "-shared", "-fPIC", "-Wl,-soname,"+name, "-Wl,--version-script="+str(version_map),
                    "-x", "c", "-", "-o", wrong], input=b"int relocanswer(void){return 97;}", check=True)
    subjects = {}
    for key, native in tools.items():
        site, graft, profile = kit["repaired"](work/key, native, archive, name)
        installed = site/"relocprobe/engine.so"
        _, index, spelling = next(row for row in kit["view"](engine)["dynamic"] if row[0] == "DT_RUNPATH")
        with engine.open("rb") as old, installed.open("rb") as fresh:
            origins = [kit["ELFFile"](file).get_section_by_name(".dynstr")["sh_offset"] for file in (old, fresh)]
        extent = len(spelling.encode()) + 1
        start = origins[0]+index
        assert engine.read_bytes()[start:start+extent] == spelling.encode()+b"\0"
        windows = [installed.read_bytes()[pos+index:pos+index+extent] for pos in origins]
        assert all(len(window)==extent and spelling.encode() not in window for window in windows)
        cleanup = {"source_index":index, "original_and_emitted_pool_offsets":origins,
                   "read_length":extent, "after_hex":[window.hex() for window in windows]}
        checks = {}
        for role, original, final, argv, flags in [
            ("provider", donor/kit["OLD"], graft, profile["argv"][2][:-1], ["--print-soname"]),
            ("importer", engine, installed, profile["argv"][3][:-1], ["--print-rpath","--print-needed"])]:
            plain = edit(native, original, work/"out", argv)
            printed = edit(native, original, work/"out", [*flags,*argv])
            expected_print = kit["OLD"]+"\n" if role == "provider" else str(donor)+"\n"+kit["OLD"]+"\nlibc.so.6\n"
            assert plain["exit"] == printed["exit"] == 0 and not plain["stdout"] and printed["stdout"] == expected_print
            assert plain["published"] == printed["published"] == sha(final)
            checks[role] = [plain, printed]
        old = kit["OLD"]
        actions = [["--replace-needed", old, name], ["--replace-needed", "libc.so.6", "ibc.so.6"]]
        libc = Path(subprocess.check_output(["cc", "-print-file-name=libc.so.6"],text=True).strip()).resolve(strict=True)
        (graft.parent/"ibc.so.6").symlink_to(libc)
        multi = []
        for pair in (actions, actions[::-1]):
            argv = pair[0] + pair[1] + ["--force-rpath", "--set-rpath", "$ORIGIN/../relocprobe.libs"]
            got = edit(native, engine, work/"out", ["--print-needed",*argv])
            assert got["exit"] == 0 and got["stdout"] == old+"\nlibc.so.6\n"
            image = kit["view"](work/"out")
            assert {n for _,n in kit["tagged"](image,"DT_NEEDED")} == {name,"ibc.so.6"}
            assert {n for _,n,_ in image["version_file"]} == {name,"ibc.so.6"}
            variant = installed.with_name("both.so")
            shutil.copy2(work/"out",variant)
            probe = "import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).answer())"
            got["multiple_guest"] = subprocess.check_output([sys.executable,"-c",probe,variant],text=True).strip()
            assert got["multiple_guest"] == "73"
            multi.append(got)
        assert multi[0] == multi[1]
        donor.rename(work/"old-provider-away")
        try:
            live = kit["process"](site, name)
            assert Path(live["actual_provider"]) == graft and live["answer"] == 73 and live["subscriber"] == 107
            graft.rename(work/"withdrawn")
            try:
                missing = kit["process"](site, name, name)
                shutil.copy2(wrong, graft)
                mismatched = kit["process"](site, name, "RELOC_1")
            finally:
                (work/"withdrawn").replace(graft)
        finally: (work/"old-provider-away").rename(donor)
        subjects[key] = dict(argv=profile["argv"], printed=checks, path_cleanup=cleanup, needed=profile["importer"]["version_file"],
                             graft_version=profile["provider"]["version_definitions"], direct=live["answer"],
                             loaded_from=str(graft.relative_to(site)), subscriber=live["subscriber"], two_replacements=multi,
                             denied=missing["exit"], missing=name, wrong_version_exit=mismatched["exit"], required="RELOC_1")
    assert subjects["preview"] == subjects["candidate"]
    return dict(source=sha(engine), original_provider=sha(donor/kit["OLD"]), shared=subjects["preview"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for label in ("preview", "candidate", "receipt"): parser.add_argument(label,type=Path)
    args=parser.parse_args()
    tools={k:v.resolve(strict=True) for k,v in [("preview",args.preview),("candidate",args.candidate)]}
    prior=json.load(gzip.open(FIXTURE/"result.json.gz"))
    work=Path(prior["original_process"]["actual_provider"]).parent.parent
    assert work.parent == Path(tempfile.gettempdir()) and work.name.startswith("wheel-versioned-relocation-")
    work.mkdir(mode=0o700)
    try:
        w=work/"split";w.mkdir()
        results=dict(native={k:sha(v) for k,v in tools.items()}, split_soname=split(w,tools), wheel=wheel(work,tools,prior),
                     tools={n:version(n) for n in ("auditwheel","pyelftools","packaging")},
                     driver_sha256=sha(Path(__file__)), input_helpers={
                         str(path.relative_to(ROOT)):sha(path) for path in (FIXTURE/"replay.py", FIXTURE/"result.json.gz",
                         ROOT/"editor/tests/comparison.py", ROOT/"editor/tests/named_paths.py",
                         ROOT/"research/compact-editor/version-interface/source-domain/wheels.py",
                         ROOT/"research/compact-editor/version-interface/replay.py")})
        args.receipt.write_text(json.dumps(results,indent=2,sort_keys=True)+"\n")
    finally: shutil.rmtree(work)
