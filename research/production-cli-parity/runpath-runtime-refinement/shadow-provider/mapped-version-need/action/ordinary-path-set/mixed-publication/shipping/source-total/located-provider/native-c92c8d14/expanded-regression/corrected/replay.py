from pathlib import Path
import sys,subprocess as sp,os,json,re,gzip,collections,hashlib
R,D=map(lambda x:Path(x).resolve(),sys.argv[1:3]);rev="6ed8613330bad0111c6a3b8845c0d8b9f8cfb2fd";F=D/"local/lean/tests";E=D/"native"
assert hashlib.sha256(E.read_bytes()).hexdigest()=="c08a20f024939600f0176b6515faeb9d8196accbcf79f8bd39c83c9d47082d5c"
files=sp.check_output(["git","-C",R,"diff-tree","--no-commit-id","--name-only","-r",rev],text=True).splitlines()
for f in files:
 assert f.startswith("lean/tests/");out=D/"local"/f;assert not out.exists();out.parent.mkdir(parents=True,exist_ok=True);out.write_bytes(sp.check_output(["git","-C",R,"show",rev+":"+f]))
for ln in sp.check_output(["git","-C",R,"ls-tree","-r",rev,"lean/tests","tests"],text=True).splitlines():
 meta,f=ln.split("\t");q=D/"local"/f;b=q.read_bytes();assert hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==meta.split()[-1];assert bool(q.stat().st_mode&0o111)==(meta.split()[0]=="100755")
with (D/"new-regression.log").open("wb")as o:s=sp.run(["sh",F/"cases/68-cli-runpath-needed-version-overlap.sh"],env=os.environ|{"PATCHELF_BIN":str(E)},stdout=o,stderr=sp.STDOUT)
assert s.returncode==0
ref=str(Path.home()/".cache/patchelf-research/retired-experiments/suite-native-parents-20261120/linked-inputs/direct/reference-patchelf")
env=dict(os.environ,PATCHELF_BIN=str(E),PATCHELF_REFERENCE=ref,PATCHELF_C_BIN=ref,PATCHELF_UPSTREAM_2B4B49D=ref,PATCHELF_TEST_LS="/nix/store/2gfxiwls9hbgwdwcy43mprchwsq36mg6-coreutils-9.11/bin/ls",PATCHELF_TEST_LS_RUNNER=str(D/"tools/usr/bin/qemu-x86_64-static"))
with (D/"expanded-local.log").open("wb")as o:r=sp.run([F/"run.sh"],cwd=F,env=env,stdout=o,stderr=sp.STDOUT)
rows=dict(re.findall(r"^\[([^]]+)\]\.\.\. (PASS|FAIL|SKIP)",(D/"expanded-local.log").read_text(),re.M));old=json.load(gzip.open(D/"suite.json.gz"))["local"];added=set(rows)-set(old);assert r.returncode==0 and len(added)==1 and all(rows[k]==v for k,v in old.items()) and all(rows[k]=="PASS"for k in added)
res={"exit":r.returncode,"counts":dict(collections.Counter(rows.values())),"verdicts":rows,"unchanged_prior_local_verdicts":len(old),"added_pass":sorted(added),"native_source":"c92c8d1436b2352795c68f6a4abe5803fe658df2","test_source":rev};(D/"expanded-local.json").write_text(json.dumps(res,indent=2)+"\n");print({k:v for k,v in res.items()if k!="verdicts"})
