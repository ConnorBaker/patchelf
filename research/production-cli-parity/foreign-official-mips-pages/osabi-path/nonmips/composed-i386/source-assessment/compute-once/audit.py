#!/usr/bin/env python3
"""Recompute matched whole retained-source costs; no compiler/build."""
import subprocess,gzip,json,sys
repo=sys.argv[1]
pin="6be92a73dcfcd1c8ebdbf66352ce8378a49179b6"
base="research/production-cli-parity/foreign-official-mips-pages/osabi-path/nonmips/composed-i386/source-assessment/owner-construction/"
def get(name): return subprocess.check_output(["git","-C",repo,"show",pin+":"+base+name])
x=json.loads(gzip.decompress(get("bindings.json.gz"))); c=json.loads(get("cost.json"))
for side in ["old","new"]:
 a,b=x[side+"-main"],x[side+"-stage"]
 for n in a.keys()&b.keys():
  assert a[n]["source"]==b[n]["source"] and a[n]["artifact"]==b[n]["artifact"],n
 extra=b.keys()-a.keys()
 print(side,{"modules":len(a|b),"physical":c[side+"-main"][1]+sum(b[n]["physical"] for n in extra),"nonblank":c[side+"-main"][2]+sum(b[n]["nonblank"] for n in extra),"stageOnlyModules":len(extra),"stageOnlyPhysical":sum(b[n]["physical"] for n in extra)})
