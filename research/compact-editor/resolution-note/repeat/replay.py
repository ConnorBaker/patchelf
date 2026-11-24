"""Recheck the finite source implication on the pinned ordinary Main interface."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent

REPO = HERE.parents[3]

def checked(path, digest):
    contents = path.read_bytes()
    actual = hashlib.sha256(contents).hexdigest()
    if actual != digest:
        raise ValueError(f"source or artifact mismatch: {path}, expected {digest}, got {actual}")
    return contents

def read_release(name):
    manifest = json.loads((HERE / (name + ".json")).read_text())
    parent = manifest.pop("extends", None)
    release = read_release(parent) if parent else {}
    for module in manifest.pop("retired_clients", []):
        for table in ("additional_proofs", "proof_sources", "proof_lines"):
            del release[table][module]
        del release["proof_interfaces"][module + ".olean"]
    for key, value in manifest.items():
        if isinstance(value, dict):
            release.setdefault(key, {}).update(value)
        else:
            release[key] = value
    return release

def version_verdicts(selected, suite, research, ledger):
    binding = selected["upstream_tests"]["version_definitions"]
    path = research / binding["receipt"]
    if path.resolve() != (ledger.parent / suite["supplementary_evidence"]["version_definitions"]).resolve():
        raise ValueError("version-definition receipt paths differ")
    report = json.loads(checked(path, binding["sha256"]))
    cpp = suite["executables"]["version_definition_cpp"]
    script = "verdef-relocate.sh"
    source = subprocess.check_output(["git", "show", selected["upstream"] + ":tests/" + script], cwd=REPO)
    if (report["upstream"] != selected["upstream"] or cpp["source"] != report["upstream"]
            or report["lean_source"] != selected["source"] or report["lean_sha256"] != selected["binary"]
            or report["cpp_sha256"] != cpp["sha256"] or cpp["sha256"] != binding["cpp_native"]
            or report["script_sha256"] != hashlib.sha256(source).hexdigest()
            or report["fixed_environment"] != {"LC_ALL":"C","PATH":"/usr/bin:/bin","ITERS":"25","SEED":"2085591"}):
        raise ValueError("version-definition test inputs differ from the selected sources and native builds")
    fixed = {}
    for profile in ("fixed", "lld"):
        group = suite["totals"]["actual_automake_runs"]["version_definition_" + profile]
        if set(group) != {"candidate", "reference"}:
            raise ValueError("unexpected subject in version-definition results")
        for name, role in (("lean", "candidate"), ("cpp", "reference")):
            run = report["profiles"][profile + "-" + name]
            verdict, = [line.split()[1] for line in run["trs"].splitlines() if line.startswith(":test-result: ")]
            if not any(line.startswith(f"{verdict} {script} (") for line in run["script_observations"]):
                raise ValueError("Automake verdict and script log differ")
            counts = {key: int(key == verdict) for key in ("PASS", "FAIL", "SKIP")}
            if group[role] != counts | {"total":1, "make_exit":run["make_status"]}:
                raise ValueError("version-definition suite totals differ from Automake")
            if profile == "fixed":
                fixed[name] = {script: verdict}
            elif verdict != binding["lld"][name]:
                raise ValueError("LLD profile differs from the source-bound run")
    return fixed

def selected_status():
    """Resolve the live plan against the independent suite and proof release."""
    research = REPO / "research"
    selected = json.loads((research / "current-plan.json").read_text())["production_current"]
    ledger = research / selected["suite"]
    suite = json.loads(ledger.read_text())
    receipt = (research / selected["suite_receipt"]).resolve()
    if receipt != (ledger.parent / suite["supplementary_evidence"]["current_receipt"]).resolve():
        raise ValueError("plan and suite ledger refer to different package test receipts")
    package_tests = json.loads(gzip.decompress(checked(receipt, selected["suite_receipt_sha256"])))
    executed_fixed = None
    if package_tests.get("schema") == "source-bound-automake-v1":
        verifier = research / "compact-editor/active-table-source/lld-first/release-ledger/verify.py"
        executed_fixed = runpy.run_path(str(verifier))["verify"](package_tests, suite, selected, research)
        tested_source = package_tests["source"]
        tested_upstream = package_tests["upstream"]
        tested_binary = package_tests["binary"]
    elif "link_inputs" in package_tests:
        tested_source = package_tests["candidate"]
        tested_upstream = package_tests["upstream"]
        tested_binary = package_tests["native"]["candidate"]
    else:
        tested_source = package_tests["source_commit"]
        tested_upstream = package_tests["upstream_cpp_and_tests"]
        tested_binary = package_tests["native"]["release"]["sha256"]
    manifest = (research / selected["proof_release"]).resolve()
    if manifest.parent != HERE:
        raise ValueError(f"unrecognized proof release: {manifest}")
    if manifest != (ledger.parent / suite["supplementary_evidence"]["current_proof_distribution"]).resolve():
        raise ValueError("plan and suite ledger refer to different proof releases")
    proof = read_release(manifest.stem)
    cost = proof["cost"]
    total = cost["main_closure"] + cost["product_proof_modules"] + cost["clients"]
    failures = [name for name, _, verdict, _ in suite["cases"] if verdict == "FAIL"]
    for key, actual in (("source", proof["commit"]), ("proof_distribution", proof.get("distribution", proof["commit"])),
                        ("proof_distribution", suite["source"]["compact_proof_distribution_commit"]),
                        ("source", suite["source"]["compact_source_commit"]),
                        ("source", tested_source), ("upstream", tested_upstream),
                        ("binary", proof["editor_sha256"]), ("binary", suite["executables"]["compact"]["sha256"]),
                        ("binary", tested_binary),
                        ("remaining_official_failures", failures)):
        if selected[key] != actual:
            raise ValueError(f"plan differs from receipt for {key}: {actual}")
    for key, actual in (("ordinary_lean", cost["main_closure"]), ("lean_with_registered_proofs", total),
                        ("native_c", cost["C"]), ("lake", cost["Lake"])):
        if selected["cost"][key] != actual:
            raise ValueError(f"plan differs from release cost for {key}: {actual}")
    if "release_support" in proof:
        support = proof["release_support"]
        package = total + cost["C"] + cost["Lake"] + support["proof_package"]
        authenticated = package + support["product_pins"] + support["verifier"] + support["receipt"]
        for key, measured in (("direct_proof_package_support", support["proof_package"]),
                              ("total_editor_and_direct_proof_package", package),
                              ("ordinary_toolchain_and_lock", support["product_pins"]),
                              ("total_with_direct_release_authentication", authenticated)):
            if selected["cost"][key] != measured:
                raise ValueError(f"plan differs from release inputs for {key}: {measured}")
    version = version_verdicts(selected, suite, research, ledger) if executed_fixed is None and "version_definitions" in selected["upstream_tests"] else {}
    for name, tool in (("lean", "compact"), ("cpp", "cpp")):
        totals = suite["totals"]
        if "combined_fixed_automake_entries" in totals:
            role = "candidate" if name == "lean" else "reference"
            tested = dict(executed_fixed[role] if executed_fixed is not None else package_tests["stock"]["profiles"]["fixed"][role]["tests"])
            for group in ("placement", "additional_packaging", "legacy_note_packages"):
                if group in package_tests:
                    cases = package_tests[group]["profiles"][role]["tests"]
                    if tested.keys() & cases.keys():
                        raise ValueError(f"overlapping fixed script list for {group}")
                    tested.update(cases)
            if name in version:
                if tested.keys() & version[name].keys():
                    raise ValueError("overlapping fixed version-definition script")
                tested.update(version[name])
            column = 2 if name == "lean" else 1
            ledger = {row[0]: row[column] for row in suite["cases"]}
            scope = selected["upstream_tests"]
            if (len(ledger), len(tested)) != (scope["distinct_script_names"], scope["distinct_tested"]):
                raise ValueError(f"distinct script counts differ from the source-bound runs for {name}")
            if tested.keys() - ledger.keys() or any(
                    verdict != tested.get(script, "UNVERIFIED") for script, verdict in ledger.items()):
                raise ValueError(f"fixed verdicts differ from the executed scripts for {name}")
            counts = totals["combined_fixed_automake_entries"][tool]
        else:
            counts = totals["automake"][tool]
        verdicts = [counts[label.upper()] for label in selected["upstream_tests"]["order"]]
        if verdicts != selected["upstream_tests"][name]:
            raise ValueError(f"plan differs from suite counts for {name}: {verdicts}")
    binary = REPO / "editor/.lake/build/bin/patchelf"
    if binary.is_file():
        checked(binary, proof["editor_sha256"])
    print(json.dumps(selected, indent=2))

def current_library(lib, work, release):
    if release["sdk"] not in subprocess.check_output(["lean","--version"],text=True):
        raise ValueError(f"wrong Lean SDK for release {release['commit']}")
    if lib is None:
        with tempfile.TemporaryFile() as archive:
            subprocess.run(["git","archive",release["commit"],"editor"],cwd=REPO,stdout=archive,check=True)
            archive.seek(0)
            subprocess.run(["tar","-x"],cwd=work,stdin=archive,check=True)
        editor = work / "editor"
        subprocess.run(["lake","build","patchelf",*release.get("targets", ["Editor.DynamicPrefixProof", "Editor.SearchPath.FirstProvider"])],
                       cwd=editor,check=True)
        lib = editor / ".lake/build/lib/lean"
    editor = lib.parents[3]
    for name, digest in release["sources"].items():
        source = checked(editor/name, digest)
        original = subprocess.check_output(["git","show",release["commit"]+":editor/"+name], cwd=REPO)
        if source != original:
            raise ValueError(f"ordinary checkout differs from the pinned source: {name}")
    checked(lib.parents[1]/"bin/patchelf", release["editor_sha256"])
    if "cost" in release:
        lengths = {p: len((editor / p).read_bytes().splitlines()) for p in release["sources"]}
        ordinary = set()
        pending = {Path("Main.lean")}
        while pending:
            source = pending.pop()
            ordinary.add(source)
            imports = subprocess.check_output(["lean", "--deps", source], cwd=editor,
                                               env=dict(os.environ, LEAN_PATH=str(lib)), text=True)
            direct = {p.relative_to(lib).with_suffix(".lean") for p in map(Path, imports.splitlines())
                      if p.is_relative_to(lib)}
            pending.update(direct - ordinary)
        main_lines = sum(lengths[str(p)] for p in ordinary)
        product_lines = sum(n for p, n in lengths.items() if p.endswith(".lean") and p != "lakefile.lean")
        cost = dict(main_closure=main_lines, product_proof_modules=product_lines - main_lines,
                    clients=sum(release["proof_lines"].values()), C=lengths["Editor/output.c"],
                    Lake=lengths["lakefile.lean"])
        if cost != release["cost"]:
            raise ValueError(f"release source counts differ: {cost}")
    return lib

def main(after=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("library", type=Path, nargs="?", help="pinned editor/.lake/build/lib/lean (portable releases build if omitted)")
    parser.add_argument("batteries", type=Path, nargs="?", default=Path.home()/"Packages/mathlib4/.lake/packages/batteries", help="checkout containing the pinned Batteries source")
    parser.add_argument("--kernel", action="store_true")
    revision = parser.add_mutually_exclusive_group()
    revision.add_argument("--status", action="store_true", help="show the live plan after checking its suite and proof release")
    revision.add_argument("--successor", action="store_true", help="verify the d1d50fec3 multi-input command")
    revision.add_argument("--clear-nodeflib", action="store_true", help="verify the clear-version, NODEFLIB and informational-option command")
    revision.add_argument("--one-input", action="store_true", help="check the two selected file clients")
    revision.add_argument("--generic", action="store_true", help="check the same two clients using the generic single-file theorem")
    releases = ["package-paths", "empty-elements"]
    portable = ["raw-open-core", "terminal-path", "no-sort", "shared-stop", "clear-write", "singleton-name", "package-debug", "named-path-cache", "covered-pht", "qualified-sections", "mips-linkage", "alpha-linkage", "fixed-sh-sparc", "retained-soname", "retained-soname-file-proofs"]
    revision.add_argument("--package-paths", dest="release", action="store_const", const="package-paths",
                          help="check the split-debug and class-aware SHRINK release")
    revision.add_argument("--release", choices=[*releases, *portable], help="verify the selected package command and its proof roots")
    parser.add_argument("--source", type=Path, help="check the deferred law on an already cached original ELF")
    args = parser.parse_args()
    if args.status:
        return selected_status()
    data = json.loads((HERE / "bindings.json").read_text())
    paired = args.one_input or args.generic or args.release
    patches = ["multi-input"] if args.successor or args.clear_nodeflib or paired else []
    if args.clear_nodeflib or paired:
        patches.append("clear-nodeflib")
    for revision_name in patches:
        manifest = json.loads((HERE / (revision_name + ".json")).read_text())
        data["interfaces"].update(manifest["interfaces"])
    current = args.release in portable
    if current:
        release = read_release(args.release)
        data.update(release)
    elif args.release:
        release = {}
        for name in releases[:releases.index(args.release) + 1]:
            release.update(json.loads((HERE / (name + ".json")).read_text()))
            data["interfaces"].update(release["interfaces"])
    if paired:
        patches.append("one-input")
    lib = args.library.resolve() if args.library else None
    if lib is None and not current:
        parser.error("a pinned editor library is required for historical releases")
    with tempfile.TemporaryDirectory(prefix="resolution-repeat-") as tmp:
        work = Path(tmp)
        env = dict(os.environ, LEAN_PATH=str(work))
        if current:
            lib = current_library(lib, work, release)

        for filename, digest in data["interfaces"].items():
            contents = checked(lib / filename, digest)
            (work / filename).parent.mkdir(parents=True, exist_ok=True)
            (work / filename).write_bytes(contents)
        proof_tools = ["Batteries/Tactic/OpenPrivate", *(release.get("proof_tools", []) if current else [])]
        for tool in proof_tools:
            source = subprocess.check_output(["git", "-C", args.batteries, "show",
                                              data["batteries"] + ":" + tool + ".lean"])
            (work / tool).parent.mkdir(parents=True, exist_ok=True)
            (work / (tool + ".lean")).write_bytes(source)
        modules = (["OneInput"] if paired else []) + ["Snapshot", "Published"]
        for module in modules:
            shutil.copyfile(HERE / (module + ".lean"), work / (module + ".lean"))
        for revision_name in patches:
            subprocess.run(["patch", "--batch", "--fuzz=0", "-s", "Published.lean", HERE / (revision_name + ".patch")],
                           check=True, cwd=work)
        if paired:
            costs = json.loads((HERE / "file-clients.json").read_text())
            proof = "Editor/DynamicPrefixProof"
            if not current:
                source_path = HERE.parents[3] / "editor" / (proof + ".lean")
                (work / (proof + ".lean")).write_bytes(checked(source_path, costs["proof_source_sha256"]))
            shutil.copyfile(HERE.parents[1] / "package-options/FlagFile.lean", work / "FlagFile.lean")
            if args.generic:
                subprocess.run(["patch", "--batch", "--fuzz=0", "-s", "-p0", "-i", HERE / "generic.patch"],
                               cwd=work, check=True)
            modules.append("FlagFile")
            if {m: len((work / (m + ".lean")).read_text().splitlines()) for m in modules} != costs["generic" if args.generic else "selected"]:
                raise ValueError("proof-client measurement mismatch")
            if not current:
                modules.insert(0, proof)
        if args.release:
            source = HERE.parents[1] / "clear-version/ClearedWord.lean"
            if not current and hashlib.sha256(source.read_bytes()).hexdigest() != release["cleared_word_sha256"]:
                raise ValueError("ordinal proof source mismatch")
            shutil.copyfile(source, work / source.name)
            modules.append("ClearedWord")
        if current:
            migration = HERE.parents[1] / "raw-provider/component-split/file-proofs.patch"
            subprocess.run(["patch", "--batch", "--fuzz=0", "-s", "-p1", "-i", migration], cwd=work, check=True)
            for module in modules:
                path = work / (module + ".lean")
                text = path.read_text().replace("if_true", "ite_true").replace("if_false", "ite_false")
                path.write_text(text)
            for patch in release.get("client_patches", []):
                subprocess.run(["patch", "--batch", "--fuzz=0", "-s", "-p0", "-i", HERE / patch],
                               cwd=work, check=True)
            for recipe in release.get("materializers", []):
                runpy.run_path(str(HERE / recipe))["materialize"](work)
            for module, origin in release.get("additional_proofs", {}).items():
                if origin:
                    shutil.copyfile(HERE / origin, work / (module + ".lean"))
                modules.append(module)
            for patch in release.get("final_client_patches", []):
                subprocess.run(["patch", "--batch", "--fuzz=0", "-s", "-p0", "-i", HERE / patch],
                               cwd=work, check=True)
            for module in modules:
                path = work / (module + ".lean")
                checked(path, release["proof_sources"][module])
                if len(path.read_bytes().splitlines()) != release["proof_lines"][module]:
                    raise ValueError(f"proof source line count changed: {module}")
        for module in [*proof_tools, *modules]:
            subprocess.run(["lean", "-DwarningAsError=true", "-DmaxHeartbeats=200000",
                            *(["-Dcbv.warning=false"] if module == "ClearedWord" and not current else []),
                            "-o", module + ".olean", module + ".lean"], check=True, cwd=work, env=env)
        audit = "import Published\n" + ("import FlagFile\n" if paired else "")
        roots = ["build_same", "build_deferred"] + (["noDefaultLib_existing"] if paired else [])
        audit += "import ClearedWord\n" if args.release else ""
        roots = ["CommandLaw." + r for r in roots]
        if args.release:
            roots += ["CommandLaw.printBefore", "selected_word"]
        if current:
            audit += "import Editor.SearchPath.FirstProvider\n"
            roots.append("FirstProvider.first_shrink")
            audit += "".join(f"import {m}\n" for m in release.get("audit_imports", []))
            roots += release.get("additional_roots", [])
        (work / "Audit.lean").write_text(audit + "".join(f"#print axioms {r}\n" for r in roots))
        command = ["lean", "-DwarningAsError=true", "-o", "Audit.olean", "Audit.lean"]
        if current:
            report = subprocess.check_output(command, cwd=work, env=env, text=True)
            print(report, end="", flush=True)
            expected = [f"'{root}' depends on axioms: [propext, Classical.choice, Quot.sound]" for root in roots]
            if report.splitlines() != expected:
                raise ValueError("release root axiom audit changed")
            for name, digest in release["proof_interfaces"].items():
                checked(work / name, digest)
        else:
            subprocess.run(command, check=True, cwd=work, env=env)
        if args.source:
            subprocess.run(["lean", "--run", HERE / "Qualify.lean", args.source.resolve()],
                           check=True, cwd=work, env=env)
        if args.kernel:
            subprocess.run(["leanchecker", "--fresh", "Audit"], check=True, cwd=work, env=env)

        if after is not None:
            after(work, env, lib)

if __name__ == "__main__":
    main()
