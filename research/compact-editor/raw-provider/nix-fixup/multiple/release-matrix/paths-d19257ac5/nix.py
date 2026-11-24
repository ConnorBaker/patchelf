"""Replay installed zlib and libpng, including a combined cache rebuild after path erasure."""
import gzip, hashlib, json, re, sys
from pathlib import Path
from tempfile import TemporaryDirectory
here=Path(__file__).resolve().parent
root=next(p for p in here.parents if (p/"editor/Editor/Dynamic.lean").is_file())
baseline,joined,cpp,scanner,target=(Path(p).resolve() for p in sys.argv[1:])
pins=["889928b7118bd979ba1380d97d3a203014d5bae4c8ca3eba469bf2a75adaf10b",
      "3ee20ed4b3d0e7ce6518666d61c26a3e2e681d819cd8858e33ff127c9099371a",
      "a3db46072249320ba3f50e8ae60d8ad848de837bd61439f84523a25dac382fbb"]
assert [hashlib.sha256(p.read_bytes()).hexdigest() for p in (baseline,joined,cpp)]==pins

def replay(path,source,args):
    old=sys.argv
    try:
        sys.argv=[str(path),*map(str,args)]
        exec(compile(source,str(path),"exec"),{"__file__":str(path),"__name__":"__main__"})
    finally:
        sys.argv=old

with TemporaryDirectory() as tmp:
    work=Path(tmp)
    tail=here.parent/"tail-1621f48b8/nix.py"
    assert hashlib.sha256(tail.read_bytes()).hexdigest()=="ba3401c5752c3ddf491b63121b1928519985e7e4f301904af63fcad16042290f"
    src,n=re.subn(r"new = \[old\[1\],.*?\]\n","new = "+repr(pins)+"\n",tail.read_text(),count=1,flags=re.S)
    assert n==1
    replay(tail,src,[baseline,joined,cpp,scanner,work/"zlib.gz"])
    data=json.loads(gzip.decompress((work/"zlib.gz").read_bytes()))
    data["sources"].update(candidate="d19257ac571c896d2862883266ea23b64ceffc72",previous="1621f48b80cfb7032170476f48c108aba22ed255")
    late=root/"research/compact-editor/shared-path-inventory/no-clobber/path-erasure/package/late/replay.py"
    path_suite=late.parent.parent/"nix.py"
    replay(path_suite,path_suite.read_text(),[baseline,joined,cpp,work/"path.gz",root])
    data["path_png"]=json.loads(gzip.decompress((work/"path.gz").read_bytes()))
    script=late.read_text().replace('("selected","delete","checked","compact","joined","cpp")','("selected","joined","cpp")').replace('late_tools["checked"]','late_tools["joined"]')
    for label,path in (("selected",baseline),("joined",joined),("cpp",cpp)):
        (work/label).symlink_to(path)
    replay(late,script,[root,work,work/"png.gz"])
    data["late_png"]=json.loads(gzip.decompress((work/"png.gz").read_bytes()))
    result=data["late_png"]["cases"]["cached.so-shrink-build"]["joined"]
    assert result["sha256"]=="84cad16e5c53527d35047bf4c021ca871d0e9838b1d4bf9d0f5c67da5959f1b4"
target.write_bytes(gzip.compress((json.dumps(data,sort_keys=True,indent=2)+"\n").encode(),mtime=0))
