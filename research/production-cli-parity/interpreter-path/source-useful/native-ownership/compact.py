import struct,subprocess,argparse,hashlib,json
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--editor',type=Path,required=True);p.add_argument('--out',type=Path,required=True);a=p.parse_args();d=a.out.resolve();d.mkdir()
def fixture(page,more,watched):
 ns=b'\0.interp\0.shstrtab\0';table=320
 b=bytearray(table+3*64)
 pcount=4 if more else 3
 struct.pack_into('<16sHHIQQQIHHHHHH',b,0,b'\x7fELF\x02\x01\x01',3,183,1,0,64,table,0,64,56,pcount,64,3,2)
 def ph(i,typ,flags,start,n,align):
  struct.pack_into('<IIQQQQQQ',b,64+56*i,typ,flags,start,start,start,n,n,align)
 ph(0,3,4,288,4,1);ph(1,1,5,0,512,page);ph(2,0x600000fb,4,watched,1,1)
 if more:ph(3,1,6,512,0,page)
 b[288:292]=b'./i\0';b[296:296+len(ns)]=ns
 def sh(i,name,t,flags,start,n):
  struct.pack_into('<IIQQQQIIQQ',b,table+i*64,ns.index(name+b'\0'),t,flags,start if flags else 0,start,n,0,0,1,0)
 sh(1,b'.interp',1,2,288,4);sh(2,b'.shstrtab',3,0,296,len(ns))
 return b

def sha(data):return hashlib.sha256(data).hexdigest()
report={"editor":sha(a.editor.read_bytes()),"cases":{}}
for case,offset,extra in (("conflict",290,False),("zero-conflict",291,False),("equal",291,False),("adjacent",292,False),("empty-load",290,True)):
    data=fixture(16,extra,offset)
    src=d/(case+".src");src.write_bytes(data)
    dest=d/(case+".out");dest.write_bytes(b"sentinel")
    wanted="./jj" if case=="zero-conflict" else "./j"
    command=[a.editor,"--page-size","16","--set-interpreter",wanted,"--output",dest,src]
    r=subprocess.run(command,capture_output=True,timeout=90)
    out=dest.read_bytes();rec=dict(input=sha(data),status=r.returncode,stderr=r.stderr.decode(),sentinel=out==b"sentinel")
    if case=="empty-load":
        assert r.returncode==1 and rec["sentinel"] and "interpreter overlaps another ELF record" in rec["stderr"]
    else:
        assert r.returncode==0,r.stderr
        start,size=struct.unpack_from("<Q",out,72)[0],struct.unpack_from("<Q",out,96)[0]
        assert out[start:start+size]==wanted.encode()+b"\0" and out[offset]==data[offset]
        rec.update(target=sha(out),start=start,size=size,outputSize=len(out),retained=data[offset])
    assert src.read_bytes()==data
    report["cases"][case]=rec
print(json.dumps(report,indent=2))
