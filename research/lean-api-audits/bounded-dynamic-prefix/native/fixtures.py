from pathlib import Path
import struct,sys,hashlib,json
def make(root):
 root.mkdir(exist_ok=True); cases={}
 for n in [0,8,512,32768]:
  for kind in (['empty'] if n==0 else ['first','early','late','none','partial']):
   width=16*n+(kind=='partial');pool=256+width+16
   stop={'empty':0,'first':0,'early':3,'late':n-1,'none':n,'partial':3}[kind]
   label=f'{n}-{kind}'; hashes=[]
   for alt in [0,1]:
    bs=bytearray(pool+16);struct.pack_into('<16sHHIQQQIHHHHHH',bs,0,b'\x7fELF\x02\x01\x01',3,183,1,0,64,176,0,64,56,2,64,1,0)
    struct.pack_into('<II6Q',bs,64,1,4,0,0x400000,0x400000,len(bs),len(bs),4096)
    struct.pack_into('<II6Q',bs,120,2,4,256,0x400100,0x400100,width,width,8)
    struct.pack_into('<II6QII',bs,176,0,3,0,0,pool,16,0,0,1,0)
    bs[pool:pool+16]=b'\0alpha\0bravo\0\0\0\0'
    for i in range(n):
     tag,val=((5,0x400000+pool),(10,16),(29,7 if alt else 1))[i] if i<3 else (1,17)
     if i==stop:tag,val=0,7+alt
     struct.pack_into('<QQ',bs,256+i*16,tag,val)
    (root/f'{label}.{alt}').write_bytes(bs);hashes.append(hashlib.sha256(bs).hexdigest())
   cases[label]=dict(n=n,kind=kind,stop=stop,width=width,sha256=hashes)
 (root/'cases.json').write_text(json.dumps(cases,indent=2)+'\n')
if __name__=='__main__':make(Path(sys.argv[1]))
