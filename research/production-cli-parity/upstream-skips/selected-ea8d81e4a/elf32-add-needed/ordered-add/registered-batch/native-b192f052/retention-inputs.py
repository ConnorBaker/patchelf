from pathlib import Path
import tarfile,sys,hashlib,json,os
p=Path(__file__).parent;d=Path(sys.argv[1]);(d/"retention").mkdir(exist_ok=True)
with tarfile.open(p/"retention-inputs.tar.gz")as t:
 for m in t.getmembers():
  assert "/" not in m.name and m.isfile();(d/"retention"/m.name).write_bytes(t.extractfile(m).read())
for row in json.loads((p/"retention-copy.json").read_text()):assert hashlib.sha256((d/"retention"/row["name"]).read_bytes()).hexdigest()==row["sha256"]
# Published fb423 mutation body; only the source pathname changes.
txt=(p/"controls-as-published.py").read_text();prefix=txt[:txt.index("archive=")].replace("Path('both-b')","Path('retention/both-b')");loop=txt[txt.index("for name in ['import'"):txt.index(' src=p/name;')]
(d/"masks").mkdir(exist_ok=True);os.chdir(d);exec(prefix+"\n"+loop+"\n src=p/name;src.write_bytes(b)\n",{})
