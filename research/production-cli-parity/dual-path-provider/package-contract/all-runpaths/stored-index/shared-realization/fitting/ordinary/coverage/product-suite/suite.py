"""Run the matched official, repository and property tests in an isolated prepared stage."""
import concurrent.futures
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

BASE = "027bebb8545be85dd5e7c0b4a9b3732ae0ca28e6"
UPSTREAM = "2b4b49d36b62690860414dd127f567be4f1f3208"
REFERENCE = "48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261"
RUNNER = "f95db89d195f71f86d67cfd898ca35fc0006c902c77e54bab65101f75956cc6d"
REPORT = "research/production-cli-parity/dual-path-provider/interpreter-publication/suite.json.gz"
GOLD = "bb790869d328f215174c1e74e5fb8cdf35e85f33"

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def run(directory, name, argv, env, cwd):
    with (directory/(name+".log")).open("wb") as log:
        return subprocess.run(argv, env=env, cwd=cwd, stdout=log, stderr=subprocess.STDOUT).returncode

def suite(stage, repo, editor, source, expected_sha):
    upstream = (stage/"up").resolve()
    build = upstream.parent/"build"
    local = stage/"local/lean/tests"
    ref = Path.home()/".cache/patchelf-research/retired-experiments/suite-native-parents-20261120/linked-inputs/direct/reference-patchelf"
    baseline = json.loads(gzip.decompress(subprocess.check_output(["git","-C",repo,"show",GOLD+":"+REPORT])))
    assert digest(editor)==expected_sha and digest(ref)==REFERENCE and digest(stage/"run-parity.py")==RUNNER
    assert subprocess.check_output(["git","-C",repo,"rev-parse",source+":lean/tests"]) == subprocess.check_output(
        ["git","-C",repo,"rev-parse",BASE+":lean/tests"])
    scripts = {p.name:digest(p) for p in (local/"cases").glob("*.sh")}
    assert scripts==baseline["localScripts"]
    fixtures = {p.name:digest(p) for p in (build/"tests").iterdir() if p.is_file()}
    assert fixtures==baseline["fixtures"]
    official_args = [sys.executable,stage/"run-parity.py","--repo",repo,"--src",upstream,"--build",build,
                     "--exe",editor,"--output",stage/"out","--suite","combined",
                     "--tool-path",str(stage/"tools/completion-tools/prefix/bin")+":/usr/bin:/bin"]
    local_env = dict(os.environ, PATCHELF_BIN=str(editor), PATCHELF_REFERENCE=str(ref), PATCHELF_C_BIN=str(ref),
                     PATCHELF_UPSTREAM_2B4B49D=str(ref),PATCHELF_TEST_LS="/nix/store/2gfxiwls9hbgwdwcy43mprchwsq36mg6-coreutils-9.11/bin/ls",
                     PATCHELF_TEST_LS_RUNNER=str(stage/"tools/usr/bin/qemu-x86_64-static"))
    with concurrent.futures.ThreadPoolExecutor(2) as workers:
        official_run=workers.submit(run,stage,"official",official_args,os.environ,stage)
        local_run=workers.submit(run,stage,"local",[local/"run.sh"],local_env,local)
        codes=[official_run.result(),local_run.result()]
    codes.append(run(stage,"invalid",[upstream/"tests/invalid-elf.sh"],dict(os.environ,srcdir=str(upstream/"tests"),top_srcdir=str(upstream)),build/"tests"))
    data=json.loads((stage/"out/results.json").read_text())
    official={r["name"]:r["exit"] for r in data["cases"]}
    official["invalid-elf"]=codes[2]
    project=dict(re.findall(r"^\[([^]]+)\]\.\.\. (PASS|FAIL|SKIP)",(stage/"local.log").read_text(),re.M))
    cur=dict(official=official,local=project,fixtures=data["initial_fixture_sha256"],tools=data["tools"],
             localScripts=scripts,officialScripts={r["name"]:r["script_sha256"] for r in data["cases"]},
             invalid=digest(upstream/"tests/invalid-elf.sh"),literalInvalid=(stage/"invalid.log").read_text(),
             localHello=digest(local/"scratch/fixtures/hello"),
             property=(stage/"out/property-rewrite.log").read_text().splitlines()[-1],
             officialSkipLogs={n:(stage/"out"/(n+".log")).read_text() for n,v in official.items() if v==77},
             localSkipLogs={n:(local/"scratch"/(n+".log")).read_text() for n,v in project.items() if v=="SKIP"})
    result=dict(source=source,native=expected_sha,priorSource=BASE,priorNative=baseline["native"],upstream=UPSTREAM,
                reference=REFERENCE,seed=data["seed"],iters=data["iters"],exit=codes,
                same={k:v==baseline[k] for k,v in cur.items()},**cur)
    out=stage/"suite.json.gz"
    out.write_bytes(gzip.compress(json.dumps(result,sort_keys=True,indent=2).encode(),mtime=0))
    print(result["same"],len(official),len(project),codes,cur["property"],flush=True)
    return result

if __name__=="__main__":
    _,stage,repo,editor,source,sha=sys.argv
    suite(Path(stage).resolve(),Path(repo).resolve(),Path(editor).resolve(),source,sha)
