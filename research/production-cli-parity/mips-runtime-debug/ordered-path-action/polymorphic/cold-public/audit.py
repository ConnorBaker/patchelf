"""Recheck final source files, import bindings, and all available compiled facets."""
import gzip,hashlib,json,subprocess
from pathlib import Path
def audit(repo,work):
 source="research/production-cli-parity/mips-runtime-debug/ordered-path-action/polymorphic/"
 def git(c,p):return subprocess.check_output(["git","-C",repo,"show",c+":"+p])
 def read(p):return json.loads(gzip.decompress(p.read_bytes()))
 def H(b):return hashlib.sha256(b).hexdigest()
 old=json.loads(gzip.decompress(git("e34089fdf26e6ca990bf79cc41f48c84f5139da9",source+"public.json.gz")))
 snapshot={};summaries={}
 for tier in ("f400","aecca","67eb"):
  d=work/tier;g=read(work/(tier+".json.gz"))
  if tier=="67eb":g|=read(work/"union.json.gz")
  rows={}
  for n,r in g.items():
   a=Path(n.replace(".","/"))
   if H((d/a.with_suffix(".lean")).read_bytes())!=r["source"]:raise ValueError((tier,n,"source"))
   facets={ext:H((d/a.with_suffix(ext)).read_bytes()) for ext in (".olean",".ir",".olean.server",".olean.private") if (d/a.with_suffix(ext)).is_file()}
   if facets[".olean"]!=r["artifact"] or any(g[dep]["artifact"]!=h for dep,h in r["direct"].items()):raise ValueError((tier,n,"import"))
   rows[n]=facets
  snapshot[tier]=rows
  summaries[tier]=dict(modules=len(g),edges=sum(len(v["direct"]) for v in g.values()),facets=sum(map(len,rows.values())))
 corrected=read(work/"67eb.json.gz")
 delta={n:{"previous":r["olean"],"clean":corrected[n]["artifact"],"imports_changed":r["imports"]!=corrected[n]["direct"]} for n,r in old.items() if corrected[n]["artifact"]!=r["olean"] or r["imports"]!=corrected[n]["direct"]}
 prevroot="research/production-cli-parity/foreign-official-mips-pages/residual-consumers/backing-insertion/source-geometry/field-image/public-realization/joined-meaning/dynamic-name-owners/proposal/public/"
 early=json.loads(gzip.decompress(git("6acfd4e7d7feb41293affb81b73d22c9e9a90de4",prevroot+"bindings.json.gz")))
 middle=read(work/"aecca.json.gz")
 stale=[n for n in early if early[n]["artifact"]!=middle[n]["artifact"]]
 if set(stale)!={"AdmitScrub","OriginalRel","CheckedCaller","MipsFullVersions"}:raise ValueError(stale)
 public=set()
 def visit(n):
  if n in public:return
  public.add(n)
  for k in corrected[n]["direct"]:visit(k)
 visit("PublicFile")
 cost=dict(modules=len(public),edges=sum(len(corrected[n]["direct"]) for n in public),physical=sum(corrected[n]["physical"] for n in public),nonblank=sum(corrected[n]["nonblank"] for n in public))
 (work/"facets.json.gz").write_bytes(gzip.compress(json.dumps(snapshot,sort_keys=True).encode(),mtime=0))
 (work/"audit.json").write_text(json.dumps(dict(counts=summaries,public_cost=cost,historical_aecca_stale=stale,previous_final_public_changes=delta),indent=2)+"\n")
 print("changed previous 67eb public samples",list(delta),flush=True)
