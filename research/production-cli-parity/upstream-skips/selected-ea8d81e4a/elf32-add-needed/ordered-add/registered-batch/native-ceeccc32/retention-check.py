from pathlib import Path
import json,sys
D=Path(sys.argv[1]);r=json.loads((D/"retention-native.json").read_text());new=[];same=[]
for n,src in r["sources"].items():
 for order in ["path-first","provider-first"]:
  a=r["cases"][n+"/previous/"+order];b=r["cases"][n+"/candidate/"+order]
  assert (b["status"]!=0)==(n=="watched"),(n,b["stderr"])
  if a["status"]==0:assert b["status"]==0 and a["sha256"]==b["sha256"],n
  if b["status"]:assert b["untouched"];continue
  for role in ["linked","mapped"]:
   old=[x[2]for x in src["reads"][role]if x[0]==1];wanted=["VER_2"if x=="libchoice.so"else x for x in old]
   assert [x[2]for x in b["reads"][role]if x[0]==1]==wanted,n
  assert b["reads"]["symbolTableNames"]==src["reads"]["symbolTableNames"],n
 if r["cases"][n+"/previous/path-first"]["status"]==0:same.append(n)
 elif n!="watched":new.append(n)
print("PASS exact eff95 successes",same,"new valid placement successes",new,"watched refusal untouched")
