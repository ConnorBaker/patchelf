"""Interpret outputs of the pinned C, production Lean and research experiments with one Lean caller."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

from tables import tables


INPUTS = {
    "bluetooth-sendto": ("3d5253cf914dc5fc2f750fa91bd21b4dbb9fce71a7c604a1c26443e6bb9b9124", "$ORIGIN/../lib"),
    "apt": ("83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01", "$ORIGIN/lib"),
    "true": ("a82c1b5fd392d72148d53992a860224ff3753cb2dc8909e9bdd1620e54ee1b88", "$ORIGIN/lib"),
}
WRITERS = {
    "upstream": "9818bc61734123938ed3fdde397a7ee0cb2d453c8037a241717e67a88e02d4cd",
    "production": "af8d54db24e33f31064078b4b36f68bcbe9c8b1cef63783164294e8c9813e75b",
}
RESEARCH = {
    "bluetooth-sendto": "c37bcbb81efaa4d294218c6e4ab9db6ccf99909f14ee964f60e47e09c97db382",
    "apt": "a08d891d9f421b443a55a17d67090169c56a760787b10c40d98a919b69e50886",
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def signature(items):
    return digest(json.dumps(items, separators=(",", ":")).encode())


def version_requirements(path):
    data = subprocess.check_output(["readelf", "-W", "-V", path], text=True, env={**os.environ, "LC_ALL": "C"})
    pairs = []
    for line in data.splitlines():
        family = re.search(r"Version: (\d+)\s+File: (\S+)\s+Cnt: (\d+)", line)
        aux = re.search(r"Name: (\S+)\s+Flags: (.*?)\s+Version: (\d+)", line)
        if family:
            pairs.append([*family.groups(), []])
        elif aux and pairs:
            pairs[-1][-1].append(list(aux.groups()))
    assert pairs and all(len(x[-1]) == int(x[2]) for x in pairs)
    return pairs


def parse(lines):
    rows, flags = {}, {}
    for line in lines.splitlines():
        parts = line.split("\t")
        if parts[0] in {"expected", "file"}:
            key = "expected" if parts[0] == "expected" else Path(parts[1]).name
            rows[key], flags[key] = [], {}
        elif parts[0] in {"ordered", "paths", "nonpaths", "reader-error"}:
            flags[key][parts[0]] = parts[1] if parts[0] == "reader-error" else parts[1] == "true"
        else:
            tag, scalar, text = parts
            text = None if text == "-" else bytes(int(b) for b in text.split(",") if b).hex()
            rows[key].append([int(tag), int(scalar), text])
    return rows, flags


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ["upstream", "production", "research-bluetooth", "research-apt", "bin-dir", "imports", "mathlib", "lake", "out"]:
        p.add_argument("--"+arg, type=Path, required=True)
    a = p.parse_args()
    a.out.mkdir(parents=True, exist_ok=False)
    env = {k: os.environ[k] for k in ("PATH", "HOME", "TMPDIR", "LANG", "ELAN_HOME") if k in os.environ}
    env.update(LC_ALL="C", LEAN_PATH=str(a.imports.resolve()))
    cli = Path(__file__).resolve().with_name("ReadEntries.lean")
    result = {"writers": WRITERS, "reader_source_sha256": digest(cli.read_bytes()),
              "reader_imports_sha256": {n: digest((a.imports/(n+".olean")).read_bytes()) for n in ("PathOrderProjection","RuntimeEntryMeaning")},
              "version_tool_sha256": digest(Path(shutil.which("readelf")).read_bytes()), "cases": {}}
    reference = cli.with_name("ReferencePath.lean")
    root = cli.parent
    env["LEAN_PATH"] = str(a.out.resolve())+os.pathsep+env["LEAN_PATH"]
    lake = [a.lake.resolve(),"env","lean","-DmaxHeartbeats=200000"]
    def lean(args):
        proc = subprocess.run([*lake,*args], cwd=a.mathlib.resolve(),env=env,text=True,capture_output=True,check=True)
        assert proc.stderr == ""
        return proc.stdout
    assert lean(["-R",root,"-o",a.out.resolve()/"ReferencePath.olean",reference]) == ""
    audit = a.out.resolve()/"Audit.lean"
    declarations = ["symbolRows","EmptyAnswers","emptyAnswers","Effect","compare","check"]
    audit.write_text("import ReferencePath\n" + "".join("#print axioms ElfDenotation.ReferencePath."+n+"\n" for n in declarations))
    result["reference_axiom_audit"] = lean([audit]).splitlines()
    result["reference_sources_sha256"] = {f:digest((root/f).read_bytes()) for f in ["ReferencePath.lean","ReferenceMain.lean","tables.py","replay.py"]}
    for writer, wanted in WRITERS.items():
        assert digest(getattr(a,writer).read_bytes()) == wanted
    for case,(source_hash, request) in INPUTS.items():
        folder = a.out/case
        folder.mkdir()
        source = folder/"source"
        original = a.bin_dir/case
        assert digest(original.read_bytes()) == source_hash
        shutil.copyfile(original, source)
        commands = {}
        outputs = []
        for writer in WRITERS:
            dest = folder/writer
            proc = subprocess.run([getattr(a,writer).resolve(), "--set-rpath",request,"--output",dest,source],
                                  env=env, capture_output=True,text=True)
            commands[writer] = {"exit":proc.returncode,"stderr":proc.stderr}
            if proc.returncode == 0:
                outputs.append(dest)
        if case in RESEARCH:
            ref = a.research_bluetooth if case == "bluetooth-sendto" else a.research_apt
            assert digest(ref.read_bytes()) == RESEARCH[case]
            dest = folder/"research"
            shutil.copyfile(ref,dest)
            outputs.append(dest)
        reader = subprocess.run([a.lake.resolve(),"env","lean","-DmaxHeartbeats=200000","--run",cli,source,request,*outputs],
                                cwd=a.mathlib.resolve(),env=env,text=True,capture_output=True,check=True)
        assert reader.stderr == ""
        controls = []
        if case == "bluetooth-sendto":
            for key,field,offset in [("dynsym","file_offset",24+16),("gnu_hash","file_offset",24),
                                     ("dynsym","dynamic_value_offset",7),("gnu_hash","dynamic_value_offset",7)]:
                changed = folder/("altered-"+key+"-"+field)
                body = bytearray(outputs[0].read_bytes())
                body[tables(outputs[0])[key][field]+offset] ^= 1
                changed.write_bytes(body)
                controls.append(changed)
        compared = lean(["--run",cli.with_name("ReferenceMain.lean"),source,request,*outputs,*controls])
        reports = {Path(k).name:v for k,v in (line.split("\t",1) for line in compared.splitlines())}
        assert all(reports[file.name] == "accepted" for file in outputs)
        for file in controls:
            assert reports[file.name] != "accepted"
        assert all(commands[n]["exit"] == 0 for n in WRITERS)
        assert len(outputs) == len(WRITERS) + int(case in RESEARCH)
        (folder/"reader.tsv").write_text(reader.stdout)
        all_rows, flags = parse(reader.stdout)
        expected = all_rows["expected"]
        versions = version_requirements(source)
        source_tables = tables(source)
        observations = {}
        for path in outputs:
            k = path.name
            if "reader-error" in flags[k]:
                observations[k] = flags[k]
                continue
            got = all_rows[k]
            wanted_nonpath = [r for r in expected if r[0] not in (15,29)]
            got_nonpath = [r for r in got if r[0] not in (15,29)]
            diffs = [{"nonpath_index":i, "expected":x, "actual":y} for i,(x,y) in enumerate(zip(wanted_nonpath,got_nonpath)) if x!=y]
            inspect = lambda l: [r for r in l if r[0] == 1]
            observed_versions = version_requirements(path)
            referents = tables(path)
            observations[k] = {**flags[k], "file_sha256":digest(path.read_bytes()),"file_bytes":path.stat().st_size,
                "entries_sha256":signature(got),"entries":len(got),
                "path_occurrences":[[i,r] for i,r in enumerate(got) if r[0] in (15,29)],
                "nonpath_count":len(got_nonpath),"nonpath_diffs_at_common_indices":diffs,
                "needed_equal":inspect(expected)==inspect(got),"needed_count":len(inspect(got)),
                "legacy_checked_gnu":reports["legacy-"+k],"reference_effect":reports[k], "tables":referents, "dynsym_rows_with_section_names_equal":referents["dynsym"]["rows_with_section_names_sha256"] == source_tables["dynsym"]["rows_with_section_names_sha256"],
                "version_requirements_equal":observed_versions==versions,"version_requirements_sha256":signature(observed_versions)}
        assert digest(original.read_bytes()) == digest(source.read_bytes()) == source_hash
        result["cases"][case] = {"source_sha256":source_hash,"runpath":request,"writers":commands,
            "expected_entries_sha256":signature(expected),"expected_entries":len(expected),
            "source_version_requirements":versions, "source_tables":source_tables,"legacy_checked_gnu_source":reports["legacy-source"], "one_byte_controls":{f.name:reports[f.name] for f in controls},"outputs":observations}
    out = a.out/"results.json"
    out.write_text(json.dumps(result,indent=2)+"\n")


if __name__ == "__main__":
    main()
