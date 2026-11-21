from pathlib import Path
import hashlib,json,sys,tempfile,subprocess,struct
from indexed import image
d=Path(sys.argv[1]);expected=json.load(open(d/'proposal/mainf400-cases.json'));sha=lambda b:hashlib.sha256(b).hexdigest()
result=[]
with tempfile.TemporaryDirectory() as tmp:
 t=Path(tmp)
 for e in expected:
  name=e['source'];src=d/'new-inputs'/name
  if not src.is_file():src=d/'fixtures'/name
  initial=src.read_bytes();assert sha(initial)==e['sourceSHA'];before=image(initial)
  for counted in ([False,True] if src.parent.name=='new-inputs' else [False]):
   raw=e['request'].encode()+(b'\0tail-X2' if counted else b'');operand=t/'operand';operand.write_bytes(raw)
   for writer in ['previous','candidate','reference']:
    dst=t/'destination';dst.write_bytes(b'sentinel');dst.chmod(0o640)
    r=subprocess.run([d/writer,*(['--force-rpath'] if e['mode']=='force' else []),'--set-rpath',('@'+str(operand) if counted else e['request']),'--output',dst,src],capture_output=True)
    output=dst.read_bytes();entry=dict(name=name,src=e['sourceSHA'],writer=writer,mode=e['mode'],requestHex=raw.hex(),output=sha(output),outSize=len(output),status=r.returncode,stdout=r.stdout.hex(),diagnostic=r.stderr.decode(errors='replace'),dstMode=oct(dst.stat().st_mode&511))
    if r.returncode!=0:
     entry['unchanged']=output==b'sentinel';assert writer!='candidate' and entry['unchanged'];result.append(entry);continue
    if writer=='candidate' and not counted:assert entry['output']==e['outputSHA']
    if writer=='previous':assert src.parent.name=='fixtures'
    try:after=image(output)
    except (ValueError,IndexError,AssertionError,struct.error) as ex:
     if writer!='reference':raise
     entry['unsupportedRead']=type(ex).__name__;result.append(entry);continue
    allroles={}
    for world,old in before.items():
     new=after[world];o=old['rows'];n=new['rows'];oldix,=[x[2] for x in o if x[1] in (15,29)];oldtext,=[bytes.fromhex(x[3]) for x in o if x[1] in (15,29)];newix,=[x[2] for x in n if x[1] in (15,29)];tag=15 if e['mode']=='force' else 29
     goal=[([tag,raw.split(b'\0')[0].hex()] if k in (15,29) else [k,text]) for _,k,_,text in o];actual=[[k,text] for _,k,_,text in n]
     
     orig=old['poolFile']+oldix;copied=new['poolFile']+oldix;location=new['poolFile']+newix;pos=new['poolFile']
     owed={i for _,k,ix,text in o if k in (0x6ffffefc,0x7ffffffd) for i in range(ix,ix+len(bytes.fromhex(text))+1)}
     seen=dict(sourceRows=o,emittedRows=n,sourceArea=[old['poolFile'],old['size']],targetArea=[new['poolFile'],new['size']],
        oldSlotBytes=initial[orig:orig+len(oldtext)+1].hex(),copiedSlotBytes=output[copied:copied+len(oldtext)+1].hex(),
        oldPhysicalAfter=output[orig:orig+len(oldtext)+1].hex(),storedRequest=output[location:location+len(raw)+1].hex(),
        extentFits=newix+len(raw)+1<=new['size'],exactRoleGoal=goal==actual)
     if writer=='candidate':
      assert goal==actual and seen['extentFits'] and bytes.fromhex(seen['storedRequest'])==raw+b'\0',(name,counted,world,seen)
      seen["oldIndex"]=oldix;seen["newIndex"]=newix;seen["changedOldPositions"]=[]
      for i in range(oldix,oldix+len(oldtext)+1):
       expect=initial[old['poolFile']+i] if i in owed else 0
       if i in owed:assert output[pos+i]==expect
       if output[pos+i]!=expect:seen["changedOldPositions"].append(i-oldix)
      assert all(nrow[2]==orow[2] for nrow,orow in zip(n,o) if orow[1] not in (15,29))
     allroles[world]=seen
    entry['readback']=allroles;result.append(entry)
  assert src.read_bytes()==initial
(d/'native-names.json').write_text(json.dumps(result,indent=2)+'\n')
