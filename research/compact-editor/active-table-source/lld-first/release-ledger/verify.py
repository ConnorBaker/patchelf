"""Reconstruct each public verdict from its winning binary's own Automake records."""
import base64
import difflib
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import subprocess

VERDICTS = ("PASS", "FAIL", "SKIP")

def require(ok, reason):
    if not ok:
        raise ValueError(reason)

def archive(path, digest):
    raw = path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == digest, f"artifact digest differs: {path}")
    return json.loads(gzip.decompress(raw))

def verdict(trs):
    values = [line.split()[1] for line in trs.splitlines() if line.startswith(":test-result: ")]
    require(len(values) == 1 and values[0] in VERDICTS, "invalid Automake result")
    return values[0]

def summary(cases, status):
    return {k: list(cases.values()).count(k) for k in VERDICTS} | {"total":len(cases), "make_exit":status}

def read_run(run, text, native, length):
    require(run["native"] == native, "run native differs")
    raw = lambda key: base64.b64decode(text[key], validate=True)
    require(hashlib.sha256(raw("make.check.stdout")).hexdigest() == run["automake_stdout_sha256"], "Automake output digest differs")
    cases = {key[:-4]:verdict(raw(key).decode()) for key in text if key.endswith(".trs")}
    ordered = run["ordered_verdicts"]
    require(len(ordered) == len(cases) and {name:result for result,name in ordered} == cases == run["tests"], "script verdict differs from TRS")
    for name, result in cases.items():
        require(any(line.startswith(f"{result} {name} (") for line in raw(name+".log").decode(errors="replace").splitlines()), "script log and TRS disagree")
    counts = summary(cases, run["make_exit"])
    require(all(counts[k] == run["totals"][k] for k in VERDICTS) and counts["total"] == run["totals"]["TOTAL"] and counts["total"] == length, "run totals differ")
    return cases, counts

def reports(receipt, research):
    fixed, groups = {}, {}
    tested = {}
    source = "editor/Editor/Versions.lean"
    baseline = "392703b1941fe471ac03553830d08214620cf00a"
    def version_lines(rev):
        return subprocess.check_output(["git","-C",research.parent,"show",rev+":"+source]).decode().splitlines(keepends=True)
    patch = difflib.unified_diff(version_lines(baseline), version_lines(receipt["source"]), fromfile="a/"+source, tofile="b/"+source)
    patch_digest = hashlib.sha256("".join(patch).encode()).hexdigest()
    for family in ("ordinary", "extra"):
        bind = receipt[family]
        path = research / bind["path"]
        report = archive(path, bind["sha256"])
        logs = archive(path.with_name("logs.json.gz"), report["logs_sha256"])
        fixtures = archive(path.with_name("fixtures.json.gz"), report["fixtures_sha256"] if family == "ordinary" else report["fixture_manifest"])
        origin = report["inputs"] if family == "ordinary" else report
        require(report["native"]["candidate"] == receipt["binary"] and report["native"]["reference"] == bind["reference"]
                and origin["upstream"] == receipt["upstream"], "suite binary or upstream mismatch")
        require(origin["version_patch"] == patch_digest, "version source patch differs")
        if family == "extra":
            require(report["candidate_base"] == baseline and report["version_source_blob"] == receipt["version_blob"], "tested version reader differs")
        require(len(fixtures) == 191, "unexpected fixture inventory")
        for profile in (("fixed", "zsh") if family == "ordinary" else ("fixed",)):
            group = "packaging_" + profile if family == "ordinary" else "additional_fixed"
            groups[group] = {}
            for role in ("candidate", "reference"):
                run = report["reports"][profile][role] if family == "ordinary" else report["fixed_runs"][role]
                text = logs[profile][role] if family == "ordinary" else logs[role]
                cases, counts = read_run(run, text, report["native"][role], 48 if family=="ordinary" else 15)
                groups[group][role] = counts
                if profile == "fixed":
                    combined = fixed.setdefault(role,{})
                    require(not combined.keys() & cases.keys(), "overlapping fixed profiles")
                    combined.update(cases)
                if family == "extra":
                    require(b"done: 25 passed, 0 failed, 8 skipped, 33 attempts (seed=2085591)" in base64.b64decode(text["property-rewrite.sh.log"], validate=True), "property seed/results differ")
        if family == "extra":
            require(report["fixed_environment"] == {"LC_ALL":"C","PATH":"/usr/bin:/bin","ITERS":"25","SEED":"2085591"}, "fixed environment differs")
            groups["version_definition_lld"] = {}
            for role in ("candidate","reference"):
                run = report["lld_22"][role]
                result = verdict(run["trs"])
                require(any(s.startswith(result+" verdef-relocate.sh (") for s in run["script_observations"]), "LLD log differs from TRS")
                require(run["make_status"] == (0 if result == "PASS" else 2), "LLD make status differs")
                tested[role] = result
                groups["version_definition_lld"][role] = summary({"verdef-relocate.sh":result}, run["make_status"])
    return fixed, groups, tested

def release_profiles(receipt, research):
    bind = receipt["profiles"]
    report = archive(research/bind["path"], bind["sha256"])
    require(report["source"] == receipt["source"] and report["upstream"] == receipt["upstream"],
            "profile source differs")
    require(report["fixed_environment"] == {"LC_ALL":"C","PATH":"/usr/bin:/bin","ITERS":"25","SEED":"2085591"},
            "profile environment differs")
    groups = {"packaging_zsh":{}, "version_definition_lld":{}}
    lld = {}
    for role, native in (("candidate", receipt["binary"]), ("reference", bind["reference"])):
        run = report["zsh"][role]
        _, counts = read_run(run["run"], run["logs"], native, 48)
        names = research/"compact-editor/raw-provider/nix-fixup/multiple/release-matrix/extent-fd0e939c8/ordinary-scripts.txt"
        require(set(run["run"]["tests"]) == set(names.read_text().splitlines()), "zsh test membership differs")
        groups["packaging_zsh"][role] = counts
        case = report["lld"][role]
        result = verdict(case["trs"])
        require(report["natives"][role] == native and case["make_status"] == (2 if result == "FAIL" else 0)
                and any(s.startswith(result+" verdef-relocate.sh (") for s in case["script_observations"]),
                "LLD run differs from native or script log")
        groups["version_definition_lld"][role] = summary({"verdef-relocate.sh":result}, case["make_status"])
        lld[role] = result
    return {"candidate":{}, "reference":{}}, groups, lld

def verify(receipt, suite, selected, research):
    if "profiles" in receipt:
        fixed, groups, lld = release_profiles(receipt, research)
        extra = receipt["profiles"]
        cpp = extra["reference"]
    else:
        fixed, groups, lld = reports(receipt, research)
        extra = receipt["extra"]
        cpp = receipt["ordinary"]["reference"]
    bind = selected["upstream_tests"]["version_definitions"]
    require(bind["receipt"] == extra["path"] and bind["sha256"] == extra["sha256"]
            and bind["cpp_native"] == extra["reference"], "version receipt differs")
    require(Path(suite["supplementary_evidence"]["version_definitions"]).name == Path(bind["receipt"]).name and
            (research.parent / "editor/tests" / suite["supplementary_evidence"]["version_definitions"]).resolve() ==
            (research / bind["receipt"]).resolve(), "ledger version receipt differs")
    require({"lean":lld["candidate"], "cpp":lld["reference"]} == bind["lld"], "LLD verdict differs from selected plan")
    require(suite["executables"]["cpp"]["sha256"] == cpp and
            suite["executables"]["version_definition_cpp"]["sha256"] == extra["reference"], "reference native differs from suite")
    source = suite["source"]
    revision = receipt["source"]
    git = lambda *args: subprocess.check_output(["git","-C",research.parent,*args])
    evidence = suite["supplementary_evidence"]
    maintained_path = research.parent / "editor/tests" / evidence["current_maintained"]
    maintained = archive(maintained_path, evidence["current_maintained_sha256"])
    actual = maintained["profiles"]["current"]
    traces = archive(maintained_path.with_name(maintained.get("calls_file","maintained-calls.json.gz")), maintained["calls_sha256"])
    calls = traces["current"]
    if "cross_comparison" in maintained:
        guest = maintained["cross_comparison"]["runs"]
        require(calls == traces["previous"] and len(calls) == maintained["same_records"], "maintained call traces differ")
        require(guest["candidate"]["native"] == receipt["binary"] and guest["previous"]["native"] == maintained["same_previous_native"]
                and all(g["code"] == 0 for g in guest.values())
                and all(guest["previous"][k] == guest["candidate"][k] for k in ("stdout","stderr"))
                and "skip" not in guest["candidate"]["stdout"].lower(), "guest comparison differs")
    require(actual["source"] == revision and actual["tool"] == receipt["binary"] and actual["status"] == 0
            and actual["test_source"] == source["compact_maintained_tests_commit"]
            and actual["test_tree"] == source["compact_maintained_tests_tree"] == git("rev-parse",actual["test_source"]+":editor/tests").decode().strip()
            and Counter(c["role"] for c in calls) == actual["counts"] and len(calls) == actual["total"],
            "maintained package calls differ from selected source and suite")
    for path, expected in source["compact_source_files_sha256"].items():
        require(hashlib.sha256(git("show",revision+":"+path)).hexdigest() == expected, "editor source digest differs")
    require(git("rev-parse",revision+":editor/Editor/Versions.lean").decode().strip() == receipt["version_blob"], "version interpretation source differs")
    makefile = git("show",receipt["upstream"]+":tests/Makefile.am").decode().replace(chr(92)+"\n"," ")
    variables = dict(line.split(" = ",1) for line in makefile.splitlines() if " = " in line)
    require(variables["TESTS"] == "$(src_TESTS) $(build_TESTS)" and variables["build_TESTS"].strip() == "$(no_rpath_arch_TESTS)", "upstream test membership changed")
    entries = variables["src_TESTS"].split() + variables["no_rpath_arch_TESTS"].split()
    bind = receipt["full_fixed"]
    report = archive(research/bind["path"], bind["sha256"])
    cpp = suite["executables"]["full_fixed_cpp"]
    require(report["upstream"] == cpp["source"] == receipt["upstream"] and report["source"] == revision
            and report["selected"] == receipt["binary"] and report["reference"] == cpp["sha256"],
            "full fixed source or native differs")
    driver = research/"compact-editor/raw-provider/nix-fixup/multiple/release-matrix/extent-fd0e939c8/ordinary.py"
    require(report["tree"] == git("rev-parse",receipt["upstream"]+":tests").decode().strip()
            and report["driver"] == hashlib.sha256(driver.read_bytes()).hexdigest()
            and report["environment"] == {"LC_ALL":"C","PATH":"/usr/bin:/bin","ITERS":"25","SEED":"2085591"},
            "full fixed source tree, driver or environment differs")
    if "candidate_only_driver" in report:
        all_roles = b'for name in ("reference","previous","candidate"):'
        original = driver.read_bytes()
        restricted = original.replace(all_roles, b'for name in ("candidate",):')
        require(original.count(all_roles) == 1 and report["candidate_only_driver"] == hashlib.sha256(restricted).hexdigest(),
                "candidate runner differs beyond role selection")
    members = git("ls-tree","-r","--name-only",receipt["upstream"],"tests").decode().splitlines()
    require(len(members) == 105 and len(report["fixtures"]) == 191, "full fixed fixture inventory differs")
    for filename in members:
        digest = hashlib.sha256(git("show",receipt["upstream"]+":"+filename)).hexdigest()
        require(report["fixtures"][filename]["sha256"] == digest, "full fixed fixture source differs: "+filename)
    groups["full_fixed"] = {}
    for role, native in (("candidate",report["selected"]),("reference",report["reference"])):
        result = report["roles"][role]
        cases, counts = read_run(result["run"], result["logs"], native, len(set(entries)))
        require(result["run"]["restored_source_blobs"] == len(members) and set(cases) == set(entries)
                and counts["make_exit"] == (2 if counts["FAIL"] else 0), "incomplete full fixed run")
        require(all(cases[k] == v for k,v in fixed[role].items()), "full and historical fixed profiles differ")
        groups["full_fixed"][role], fixed[role] = counts, cases
    if "previous" in report["roles"]:
        previous = report["roles"]["previous"]
        cases, _ = read_run(previous["run"], previous["logs"], report["previous"], len(set(entries)))
        require(previous["run"]["restored_source_blobs"] == len(members)
                and report["previous"] == suite["baseline"]["native_sha256"] and cases == fixed["candidate"],
                "complete predecessor comparison differs")
    require(groups == suite["totals"]["actual_automake_runs"], "measured profile counts differ from ledger")
    for role, column, name in (("candidate",2,"compact"),("reference",1,"cpp")):
        expected = fixed[role]
        rows = [(r[0],r[column]) for r in suite["cases"]]
        require(all(v == expected.get(k,"UNVERIFIED") for k,v in rows), "fixed verdict differs from TRS")
        require(set(expected) <= dict(rows).keys() and len(expected)==len(set(entries)) and set(dict(rows))==set(entries) and len(rows)==len(set(entries))==74 and len(entries)==75, "script inventory differs")
        for key, sequence in (("distinct_scripts",dict(rows).values()),("combined_fixed_automake_entries",[dict(rows)[k] for k in entries])):
            counts = Counter(sequence)
            require(suite["totals"][key][name] == {k:counts[k] for k in (*VERDICTS,"UNVERIFIED")} | {"total":len(sequence)}, "ledger totals differ")
    return fixed
