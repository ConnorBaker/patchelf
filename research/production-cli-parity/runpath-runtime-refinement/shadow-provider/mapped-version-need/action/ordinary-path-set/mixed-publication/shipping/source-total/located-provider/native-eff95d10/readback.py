from pathlib import Path
import json,sys
D=Path(sys.argv[1]);r=json.loads((D/"located-native.json").read_text());n=0
for key,v in r["cases"].items():
 label,name,editor,order=key.split("/")
 if editor!="candidate" or v["status"]:continue
 old=r["sources"][label]["reads"];new=v["reads"]
 for role in ["linked","mapped"]:
  wanted=[name if x[2]=="libchoice.so" else x[2] for x in old[role] if x[0]==1]
  assert [x[2] for x in new[role] if x[0]==1]==wanted,key
 assert new["symbolTableNames"]==old["symbolTableNames"],key
 assert [[a[1] for a in row[1]] for row in new["mappedVersionNeeds"]]==[[a[1] for a in row[1]] for row in old["mappedVersionNeeds"]],key
 n+=1
assert n==36
print("PASS 36 native outputs: retained linked/mapped NEEDED order, symbols and version auxiliary names")
