from pathlib import Path
import hashlib,json,subprocess
w=Path(__file__).parent;o=w/'cli-controls';o.mkdir(exist_ok=False);binary=w/'source/lean/.lake/build/bin/patchelf'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
cases=[]
for name,ih,oh in [('true','a82c1b5fd392d72148d53992a860224ff3753cb2dc8909e9bdd1620e54ee1b88','870103b8c845f2f0b94b17ebda00b0d1889ae4865f6a0dc38661115170000178'),('apt','83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01','72b3b8da052e5b595f34a478d185f534caa3d2d4e222f129d6d63857fb8bcadb')]:
 src=Path('/usr/bin')/name;assert sha(src)==ih
 for negative in [False,True]:
  dst=o/('missing-parent/'+name if negative else name+'.elf');args=[str(binary),'--set-rpath','$ORIGIN/lib','--output',str(dst),str(src)]
  r=subprocess.run(args,capture_output=True,text=True);row={'input':str(src),'source_sha256':ih,'request':'$ORIGIN/lib','args':args,'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr,'output_exists':dst.exists(),'output_sha256':sha(dst) if dst.exists() else None,'source_unchanged':sha(src)==ih}
  if negative:assert r.returncode!=0 and not dst.exists(),row
  else:assert r.returncode==0 and sha(dst)==oh,row
  assert row['source_unchanged'];cases.append(row)
(w/'cli-controls.json').write_text(json.dumps({'status':'pass','binary_sha256':sha(binary),'scope':'Normal production CLI only; no edited ELF execution; no filesystem atomicity claim.','cases':cases},indent=2)+'\n');print(json.dumps(cases))
