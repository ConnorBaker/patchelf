"""Rebuild the proof against a source/ABI-verified warm normal + earlier-root tier and run original/control pairs."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SDK = Path.home()/".cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin"
SOURCE = Path("/nix/store/nhphqkv18x8fpf3flz0bsm1h554pawn7-glibc-2.44-57/lib/ld-linux-aarch64.so.1")
LEAVES = ['OSPathFrame', 'OSFiltered', 'DeclaredAdd', 'Spell', 'Ready', 'File', 'PrefixOriginal', 'NativeHeaderFrame', 'RowsCongruent', 'DecodedFrame', 'TypedFields', 'NamedRows', 'TypedValidity', 'TypedFile', 'CoverLookup', 'PrefixSupport', 'DeclaredPrefix', 'PrefixLayout', 'PrefixValidity', 'ShiftedRelocations', 'CoordFrame', 'PrefixRelocations', 'PrefixPublication']
PRODUCT = "a2d8c35487b3163a407f4df9709fab2518af3aed"
ERROR = "output sections overlap each other or the section header table"
RELOC = "path edit changes runtime relocations"

def sha(data):
    return hashlib.sha256(data).hexdigest()

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("prefix",type=Path)
    ap.add_argument("--sdk",type=Path,default=SDK)
    ap.add_argument("--source",type=Path,default=SOURCE)
    ap.add_argument("--baseline",action="store_true",help="require all prior section extents disjoint, including the moved pair")
    ap.add_argument("--sources",type=Path,help="optional flat source pack for dependency-reconstruction checks")
    ap.add_argument("--native",type=Path,help="optional original suite's frozen a2d8 executable")
    args=ap.parse_args()
    base=args.prefix.resolve()
    sdk=args.sdk.resolve()
    inputs=json.loads((HERE/"controls.json").read_text())
    graph=json.loads(gzip.decompress((HERE/"bindings.json.gz").read_bytes()))
    if not args.baseline: graph.update(json.loads((HERE/"improved.json").read_text()))
    repo=Path(subprocess.check_output(["git","rev-parse","--show-toplevel"],cwd=HERE,text=True).strip())
    with tempfile.TemporaryDirectory(prefix="elf-prefix-public-") as tmp:
        d=Path(tmp)
        env={"PATH":str(sdk)+":"+os.environ["PATH"],"LEAN_PATH":str(d)+":"+str(base)}
        def run(*cmd,rc=0):
            r=subprocess.run(cmd,env=env,cwd=d,text=True,capture_output=True)
            if r.returncode!=rc: raise RuntimeError((cmd,r.returncode,r.stdout,r.stderr))
            return r
        def bind(n,p):
            z=graph[n]
            assert sha(p.with_suffix(".lean").read_bytes())==z["src"],n
            for ext,h in z["facets"].items(): assert sha(p.with_suffix(ext).read_bytes())==h,(n,ext)
            deps=[Path(k) for k in run(sdk/"lean","--deps",p.with_suffix(".lean")).stdout.splitlines()]
            actual={k.resolve() for k in deps if k.is_relative_to(d) or k.is_relative_to(base)}
            expected={(d if c in LEAVES else base)/(c.replace(".","/")+".olean") for c in z["imports"]}
            assert actual==expected,(n,actual^expected)
        for n in graph:
            if n not in LEAVES: bind(n,base/n.replace(".","/"))
        # The prior wire-validity recipe rebound these two old proof sources to their narrow imports.
        def wire(n):
            git=lambda rev,path: subprocess.check_output(["git","show",rev+":"+path],cwd=repo,text=True)
            if n=="RowsCongruent":
                src=git("027bebb8545be85dd5e7c0b4a9b3732ae0ca28e6","lean/Patchelf/Elf/ByteRoundtrip.lean")
                return ("import Patchelf.Elf.Parser\nnamespace Patchelf.Elf\nopen Layout\n"+src[src.index("theorem decodeDynamicLoop_congr"):src.index("/-! ## .dynamic section discharge",src.index("theorem decodeDynamicLoop_congr"))]+"end Patchelf.Elf\n").encode()
            path="research/production-cli-parity/path-insertion/validation/DecodedFrame.lean"
            return git("63d4bc04c77dbd740b425044ab1554aad0472910",path).replace("Patchelf.Elf.ByteRoundtrip","RowsCongruent").encode()
        for n in LEAVES:
            src=HERE/(n+".lean")
            if src.exists(): data=src.read_bytes()
            elif n=="DeclaredPrefix" and args.baseline:
                block=subprocess.check_output(["git","show","483bff1ff:"+'research/production-cli-parity/add-rpath-composition/role-transfer/common-index/public/named-site/record-backed-roles/split-stop/shared-rows/normal-native-fabc99469/retained-bootstrap/storage-policy/scheduled-emission/per-role/declared-geometry/initial.patch'],cwd=repo)
                source=subprocess.check_output(["git","show","483bff1ff:"+'research/production-cli-parity/add-rpath-composition/role-transfer/common-index/public/named-site/record-backed-roles/split-stop/shared-rows/normal-native-fabc99469/retained-bootstrap/storage-policy/scheduled-emission/per-role/declared-geometry/DeclaredPrefix.lean'],cwd=repo)
                (d/"declared-source").write_bytes(source)
                data=subprocess.run(["patch","-s","-o","-","declared-source"],input=block,cwd=d,check=True,capture_output=True).stdout
            elif n in ("RowsCongruent","DecodedFrame"): data=wire(n)
            elif args.sources and (args.sources/(n+".lean")).exists() and sha((args.sources/(n+".lean")).read_bytes())==graph[n]["src"]: data=(args.sources/(n+".lean")).read_bytes()
            else: data=subprocess.check_output(["git","cat-file","blob",graph[n]["blob"]],cwd=repo)
            (d/(n+".lean")).write_bytes(data)
            run(sdk/"lean","-DwarningAsError=true","-o",n+".olean",n+".lean")
            bind(n,d/n)
        run(sdk/"leanchecker","--fresh","PrefixPublication")
        audit='import PrefixPublication\nimport Lean\nopen Lean Elab Command\nrun_elab do\n  let e ← getEnv\n  let mut c := 0\n  for (n,_) in e.constants.toList do\n    let some i := e.getModuleIdxFor? n | continue\n    if ['+','.join('`'+n for n in LEAVES)+'].contains e.header.moduleNames[i]! then\n      let a ← Lean.collectAxioms n\n      unless a.all ([``propext,``Classical.choice,``Quot.sound].contains ·) do throwError m!"{n} {a}"\n      c := c+1\n  logInfo m!"standard {c}"\n'
        (d/"Audit.lean").write_text(audit)
        print(run(sdk/"lean","-DwarningAsError=true","Audit.lean").stdout.strip())
        (d/"MainCase.lean").write_text("import Patchelf.Main\n")
        if args.native: assert sha(args.native.read_bytes())=="c7a0a5d73ac190f12695a0a6082ff3190e15137585a273f7be56251881c83013"
        src=args.source.read_bytes()
        (d/"original").write_bytes(src)
        def invoke(label,operand,rc=0,why=None):
            source=d/label
            out=d/(label+".out")
            out.write_bytes(b"SENT")
            editor=[args.native.resolve()] if args.native else [sdk/"lean","--run","MainCase.lean"]
            r=run(*editor,"--add-rpath",operand,"--output",out,source,rc=rc)
            assert r.stderr==("patchelf: "+why+"\n" if why else "") and r.stdout=="",(label,r)
            assert sha(source.read_bytes())==inputs[label]["input"] and sha(out.read_bytes())==inputs[label]["output"],label
            mode=inputs[label]["mode"]
            expected=str(out) if mode in ("emit","repaired") else inputs[label]["except"]
            result=run(sdk/"lean","--run",HERE/"Case.lean",source,operand,mode,expected)
            print(label,result.stdout.strip())
            if mode!="refuse":
                typed=run(sdk/"lean","--run",HERE/"TypedCase.lean",source,operand)
                print(label,typed.stdout.strip())
            failure=inputs[label].get("baseline_error" if args.baseline else "improved_error",inputs[label].get("source_error"))
            public=run(sdk/"lean","--run",HERE/"PublicationCase.lean",source,operand,
                       "refusal" if failure else "repeat" if label=="again" else "first",failure or out)
            print("qualified",label,public.stdout.strip())
            return out.read_bytes()
        first="$ORIGIN/../lib"
        more="$ORIGIN/plugins"
        once=invoke("original",first)
        (d/"again").write_bytes(once)
        invoke("again",more)
        def dyn(data,tag):
            ph=struct.unpack_from("<Q",data,32)[0]
            sz,num=struct.unpack_from("<HH",data,54)
            at=next(struct.unpack_from("<Q",data,p+8)[0] for p in range(ph,ph+sz*num,sz) if struct.unpack_from("<I",data,p)[0]==2)
            return next(p for p in range(at,at+416,16) if struct.unpack_from("<Q",data,p)[0]==tag)
        b=bytearray(once);a=dyn(b,14);z=dyn(b,29);b[a:a+16],b[z:z+16]=b[z:z+16],b[a:a+16]
        (d/"nonterminal").write_bytes(b);invoke("nonterminal",more)
        for name,va in [("rela-overlap",128),("rela-first",64)]:
            b=bytearray(src);struct.pack_into("<Q",b,dyn(b,7)+8,va);(d/name).write_bytes(b)
            invoke(name,first,*( (1,RELOC) if va==128 else () ))
        b=bytearray(src);i=struct.unpack_from("<Q",b,40)[0]+20*64+32;assert b[i]==18;b[i]=21
        (d/"section-cross").write_bytes(b);invoke("section-cross",first,1,ERROR)
        b=bytearray(src);r=struct.unpack_from("<Q",b,40)[0]+20*64
        struct.pack_into("<Q",b,r+24,0x848);struct.pack_into("<Q",b,r+32,1)
        (d/"repaired").write_bytes(b);invoke("repaired",first)

if __name__=="__main__":
    main()
