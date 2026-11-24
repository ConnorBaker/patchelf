"""Regenerate the recorded wheel and run its actual importer through the published file law."""
from pathlib import Path
import gzip
import hashlib
import json
import os
import runpy
import shlex
import shutil
import subprocess
import sys
import tempfile
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
PACKAGE = runpy.run_path(str(HERE / "replay.py"))
REPO = PACKAGE["REPO"]
sha = PACKAGE["sha"]


def interfaces(editor):
    ordinary = editor / ".lake/build/lib/lean"
    proofs = editor / "proofs/.lake/build/lib/lean"
    ext = editor / "proofs/.lake/packages/batteries/.lake/build/lib/lean"
    tools = [ext / ("Batteries/Tactic/OpenPrivate"+s)
             for s in (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")]
    tools.append(ext / "Batteries/Lean/LawfulMonad.olean")
    def fingerprint(files):
        out=hashlib.sha256()
        for f in sorted(files):
            out.update(f.relative_to(editor).as_posix().encode()+b"\0"+bytes.fromhex(sha(f)))
        return out.hexdigest()
    return (ordinary, proofs, ext), {"product_interfaces":fingerprint(ordinary.rglob("*.olean")),
                                    "proof_interfaces":fingerprint([*proofs.rglob("*.olean"),*tools])}


def certify(work, native, editor, prior, receipt, timestamp):
    libs, fingerprints = interfaces(editor)
    direct_file=REPO/"research/compact-editor/resolution-note/repeat/direct-shared-roster.json"
    direct=json.loads(direct_file.read_text())
    assert direct["editor_sha256"]==sha(native)==prior["profiles"]["candidate"]["native"]
    assert all(v==direct["bindings"][k] for k,v in fingerprints.items())
    wheel,donor=PACKAGE["PACKAGE"]["make"](work,False,True)
    # The builder uses ZIP local timestamps. Reproduce the recorded archive, including metadata.
    with ZipFile(wheel) as z:
        data=[(entry,z.read(entry)) for entry in z.infolist()]
    with ZipFile(wheel,"w") as z:
        for entry,contents in data:
            entry.date_time=tuple(timestamp)
            z.writestr(entry,contents)
    assert sha(wheel)==prior["original_wheel"] and sha(donor/PACKAGE["OLD"])==prior["source_provider"]
    src=work/"engine.so"; assert sha(src)==prior["source_engine"]
    d=work/"certified"
    recorder=work/"capture-patchelf"
    actual_src,actual_provider=work/"actual-importer",work/"actual-graft"
    recorder.write_text("#!/bin/sh\nset -eu\nfor f do :; done\ncase \"$1\" in\n"+
                        "--replace-needed) /bin/cp -- \"$f\" "+shlex.quote(str(actual_src))+";;\n"+
                        "--set-soname) /bin/cp -- \"$f\" "+shlex.quote(str(actual_provider))+";;\nesac\n"+
                        "exec "+shlex.quote(str(native))+" \"$@\"\n")
    recorder.chmod(0o755)
    site,_,_=PACKAGE["repaired"](d,recorder,wheel,prior["library_name"])
    assert actual_src.read_bytes()==src.read_bytes() and actual_provider.read_bytes()==(donor/PACKAGE["OLD"]).read_bytes()
    out=site/"relocprobe/engine.so"
    assert sha(out)==prior["profiles"]["candidate"]["importer_sha256"]
    pattern='execve("'+str(d/"patchelf")+'", ['
    events=[s for s in (d/"trace").read_text().splitlines() if pattern in s and s.endswith("= 0")]
    line,=[s for s in events if '"--replace-needed"' in s]
    argv=json.loads("["+line.split('", [',1)[1].split("], ",1)[0]+"]")[1:]
    direct_events=[s for s in (d/"trace").read_text().splitlines()
                   if ('execve("'+str(native)+'", [') in s and s.endswith("= 0")]
    direct_args=[json.loads("["+s.split('", [',1)[1].split("], ",1)[0]+"]")[1:] for s in direct_events]
    assert argv in direct_args and len(direct_args)==len(events)==4
    edit,old,new,mode,setter,path,file=argv
    assert [edit,mode,setter]==["--replace-needed","--force-rpath","--set-rpath"]
    mid=d/"mid.so"
    subprocess.run([native,mode,setter,path,"--output",mid,src],check=True)
    args=d/"proof-args"
    args.write_text("\n".join(map(str,[actual_src,mid,out,file,old,new,path])))
    env=os.environ|{"WHEEL_PROOF_ARGS":str(args),"LEAN_PATH":os.pathsep.join(map(str,[libs[1],libs[0],libs[2]]))}
    proof=subprocess.run(["lean","-DwarningAsError=true",HERE/"Probe.lean"],env=env,capture_output=True,text=True,check=True)
    assert proof.stdout.strip()=="2 first writes; 2 second writes; both files match" and not proof.stderr
    return {"source_wheel_sha256":sha(wheel),"zip_local_timestamp":timestamp,
            "original_importer_sha256":sha(src),"original_provider_sha256":sha(donor/old),
            "full_argv":argv,"verified_direct_execve":len(direct_args),"actual_pre_edit_importer":sha(actual_src),
            "actual_pre_edit_graft":sha(actual_provider),"native":sha(native),"source_receipt_sha256":sha(receipt),
            "selected_distribution":direct["distribution"],"direct_receipt_sha256":sha(direct_file),
            "interfaces":fingerprints,"probe_sha256":sha(HERE/"Probe.lean"),"replay_sha256":sha(Path(__file__)),
            "sdk":subprocess.check_output(["lean","--version"],text=True).strip(),
            "ordinary_intermediate_sha256":sha(mid),"auditwheel_output_sha256":sha(out),
            "certificate":proof.stdout.strip()}


if __name__=="__main__":
    native,editor,output=(Path(p).resolve() for p in sys.argv[1:])
    receipt=HERE/"result.json.gz"
    with gzip.open(receipt,"rt") as f:prior=json.load(f)
    work=Path(prior["original_process"]["actual_provider"]).parent.parent
    assert work.parent==Path(tempfile.gettempdir()) and work.name.startswith("wheel-versioned-relocation-")
    work.mkdir(mode=0o700,exist_ok=False)
    try:
        result=certify(work,native,editor,prior,receipt,[2026,11,24,10,58,14])
        output.write_bytes(gzip.compress((json.dumps(result,sort_keys=True,indent=2)+"\n").encode(),mtime=0))
    finally:
        shutil.rmtree(work)
