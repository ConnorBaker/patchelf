from pathlib import Path
import json,struct,re,subprocess,sys
w=Path(sys.argv[1]);d=w/'lib';src=(d/'source').read_bytes();geo=json.loads((d/'coordinates.json').read_text());sy='_ZN3nix24S3BinaryCacheStoreConfig3docB5cxx11Ev'
old=src[geo['lo']:geo['lo']+geo['oldlen']];new=(d/'request').read_bytes()
change=next(i for i,(x,y) in enumerate(zip(old,new)) if x!=y)
loader=re.search(r'program interpreter: ([^\]]+)',subprocess.check_output(['readelf','-lW',w/'cli/source'],text=True)).group(1)
interp=Path(loader);sysargs=[loader,'--library-path',str(interp.parent),str(w/'probe')]
ss=[struct.unpack_from('<II4QII2Q',src,j) for j in range(struct.unpack_from('<Q',src,40)[0],len(src)-63,64)][:struct.unpack_from('<H',src,60)[0]]
dyna=next(s for s in ss if s[1]==11);pool=ss[dyna[6]]
patch=(d/geo['file']).read_bytes()[geo['lo']:geo['lo']+len(old)+1];(w/'watch').mkdir()
rows=[]
for label,idx in [('equal-before',change-1),('changed',change),('gap',len(old)-1),('nul',len(old))]:
 wd=w/'watch'/label;wd.mkdir();(wd/'providers').symlink_to(d/'providers',target_is_directory=True);b=bytearray(src);hits=0
 for s in ss:
  if s[1] not in [2,11]:continue
  st=ss[s[6]]
  for j in range(s[4],s[4]+s[5],s[9]):
   name=struct.unpack_from('<I',src,j)[0]+st[4]
   if src[name:name+len(sy)+1] == sy.encode()+b'\0':
    b[j+4]=(b[j+4]&0xf0)|1
    struct.pack_into('<HQQ',b,j+6,dyna[6],pool[3]+geo['index']+idx,1);hits+=1
 assert hits==2
 pos=geo['lo']+idx
 result={}
 for kind in ['original','naive','reserved']:
  out=wd/kind;c=bytearray(b)
  if kind!='original': c[geo['lo']:geo['lo']+len(patch)]=patch
  if kind=='reserved' and idx>len(new):c[pos]=b[pos]
  out.write_bytes(c);r=subprocess.run(sysargs+[str(out),sy],capture_output=True,text=True)
  result[kind]=[r.returncode,r.stdout.strip(),r.stderr.strip(),c[pos]]
 rows.append([label,idx,result])
 print(label,idx,result,flush=True)
(w/'watch.json').write_text(json.dumps(rows,indent=2))
