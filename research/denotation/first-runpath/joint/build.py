"""Build the original-entry comparison, run the version regression and reopen the callback array."""
import json
from pathlib import Path
import runpy
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
reference = runpy.run_path(str(HERE.parent/"construction/replay.py"))


def alignment_controls(work, native, original, reason):
    h, run = reference["h"], reference["run"]
    source = original.read_bytes()
    _, shoff, _, ss = h["directory"](source)
    arr, = [i for i,s in ss if s[1] == 15]
    pool, = [s[6] for _,s in ss if s[1] == 6]
    changed, out = work/"alignment-input", work/"alignment-output"
    results = []
    for index, alignment, accepted in [(arr,0,True), (pool,32,False)]:
        assert ss[index][1][3] % max(1,alignment) == 0
        data = bytearray(source)
        struct.pack_into("<Q",data,shoff+index*64+48,alignment)
        changed.write_bytes(data)
        out.write_bytes(b"sentinel")
        result = run(native,"--set-rpath",reference["path"],"--output",out,changed,check=False)
        if accepted:
            assert result.returncode == 0
            section = h["directory"](out.read_bytes())[3][index][1]
            assert section[8] == 0 and section[3] % 8 == 0
        else:
            assert result.returncode == 1 and result.stderr == reason and out.read_bytes() == b"sentinel"
        results.append([index,alignment,result.returncode,reference["digest"](out)])
    return results


def check(work, native):
    run, h = reference["run"], reference["h"]
    script = work/"verdef-relocate.sh"
    script.write_bytes(run("git","show",h["SHA"]+":tests/verdef-relocate.sh",cwd=reference["ROOT"]).stdout)
    script.chmod(0o755)
    case = run(script,cwd=work,env=h["FIXED"] | {"PATCHELF":str(native),"PATCHELF_DEBUG":"1"})
    assert b"linker 'lld': .gnu.version_d" in case.stdout
    fixture = work/"original"
    fixture.mkdir()
    h["sources"](fixture)
    original = fixture/"vexe-lld"
    output = work/"scratch/verdef-relocate/vexe-lld"
    sdk = h["SDK"]
    env = h["FIXED"] | {"PATH":str(sdk)+":"+h["FIXED"]["PATH"],
                         "LEAN_PATH":str(native.parents[1]/"lib/lean")}
    mapped = subprocess.check_output([sdk/"lean","-DwarningAsError=true","--run",HERE/"Mapping.lean",original,output],env=env,text=True)
    selected = reference["ROOT"]/"editor/.lake/build/bin/patchelf"
    reason = b"patchelf: no suitable startup DYNAMIC mapping\n"
    for exe in [selected,native]:
        out = work/"unchanged"
        out.write_bytes(b"sentinel")
        failed = run(exe,"--set-rpath","/lib/"+"r"*3000,"--output",out,original,check=False)
        assert failed.returncode == 1 and failed.stderr == reason and out.read_bytes() == b"sentinel"
    return {"source":reference["release"],"upstream":h["SHA"],"source_hashes":{
        f:reference["digest"](HERE/f) for f in ["FirstRunpath.lean","entry.patch","Mapping.lean"]},
        "selected":reference["native_cost"](selected),"candidate":reference["native_cost"](native),
        "original":reference["digest"](original),"emitted":reference["digest"](output),"bytes":output.stat().st_size,
        "verdef":[h["versions"](x) for x in [original, output]],"script":case.stdout.decode().splitlines(),
        "page_bytes_file_offset_va_value_protected":mapped.splitlines(),"both_refuse":reason.decode().strip(),
        "declared_alignments_section_alignment_exit_output":alignment_controls(work,native,original,reason)}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-joint-rebuild-") as tmp:
        work = Path(tmp)
        exe = Path(sys.argv[1]).resolve() if len(sys.argv)>1 else reference["build"](work,HERE)
        print(json.dumps(check(work,exe),indent=2))
