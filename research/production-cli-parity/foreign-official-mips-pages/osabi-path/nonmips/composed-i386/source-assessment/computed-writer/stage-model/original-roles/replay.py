"""Verify the linked-role and relocation join against its source-bound 8cc research and product tiers."""
import argparse,gzip,hashlib,json,os,shutil,subprocess,tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    ap=argparse.ArgumentParser()
    for k in ("sdk","product","prepared","repo"):
        ap.add_argument("--"+k,type=Path,required=True)
    a=ap.parse_args()
    sdk,prod,prepared,repo=(p.resolve() for p in (a.sdk,a.product,a.prepared,a.repo))
    expected=json.loads(gzip.decompress((here/"bindings.json.gz").read_bytes()))
    assert sha(sdk/"lean")==expected["compiler"]
    roots=[prepared/"publication",prepared/"outer",prepared,prod]
    with tempfile.TemporaryDirectory(prefix="original-i386-roles-") as temp:
        w=Path(temp)
        prefix=[w,*roots]
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,prefix)),PATH=str(sdk)+os.pathsep+os.environ["PATH"])
        for name,infos in expected["nodes"].items():
            if name=="OriginalRoles":continue
            base=roots[infos["root"]]/name.replace(".","/")
            for ext,h in infos["hashes"].items():
                assert sha(Path(str(base)+ext))==h,(name,ext)
        shutil.copyfile(here/"OriginalRoles.lean",w/"OriginalRoles.lean")
        shutil.copyfile(here/"Cases.lean",w/"Cases.lean")
        subprocess.run([sdk/"lean","-DwarningAsError=true","-o","OriginalRoles.olean","OriginalRoles.lean"],env=env,cwd=w,check=True)
        subprocess.run([sdk/"leanchecker","OriginalRoles"],env=env,cwd=w,check=True)
        src=subprocess.check_output(["git","-C",repo,"show","2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386"])
        (w/"source").write_bytes(src)
        res=subprocess.check_output([sdk/"lean","-DwarningAsError=true","--run","Cases.lean","source"],env=env,cwd=w,text=True)
        assert res==(here/"results.log").read_text()
        print(res,end="")
if __name__=="__main__":main()
