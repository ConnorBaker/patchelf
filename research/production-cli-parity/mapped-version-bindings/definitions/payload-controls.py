import pathlib,struct,subprocess,json,hashlib,sys
P=pathlib.Path
base=P(sys.argv[3]); out=P(sys.argv[2]);out.mkdir()
bin=P(sys.argv[1]); report={}
for label,addr,local in [('same-aux-object',0x1f8,14),('changed-aux-object',0x1f8,15),('changed-pointer-object',0x1f0,14)]:
 b=bytearray((base/'shared.so').read_bytes())
 struct.pack_into('<I',b,0x1f8,local)
 struct.pack_into('<II',b,0x3010+4,addr,4); b[0x3010+12]=1;struct.pack_into('<H',b,0x3010+14,6)
 src=out/(label+'.so');dst=out/(label+'-out.so');src.write_bytes(b);dst.write_bytes(b'sentinel')
 candidate=bytearray(b);struct.pack_into('<I',candidate,0x2f84,31);src.with_suffix('.candidate').write_bytes(candidate)
 p=subprocess.run([bin,'--replace-needed','old.so','V2','--output',dst,src],capture_output=True)
 report[label]={'status':p.returncode,'diagnostic':p.stderr.decode(),'source':hashlib.sha256(b).hexdigest(),'target':hashlib.sha256(dst.read_bytes()).hexdigest(),'sourceUnchanged':src.read_bytes()==b,'sentinel':dst.read_bytes()==b'sentinel'}
 assert (p.returncode==0)==(label=='same-aux-object'), report[label]
 assert src.read_bytes()==b
 if p.returncode:assert dst.read_bytes()==b'sentinel'
(out/'report.json').write_text(json.dumps(report,indent=2))
print(json.dumps(report,indent=2))

collision=bytearray((base/'shared-out.so').read_bytes())
assert collision[0x1aa:0x1b0]==b'old.so'
collision[0x1aa:0x1b0]=b'old.t_'
(out/'hash-collision.so').write_bytes(collision)
