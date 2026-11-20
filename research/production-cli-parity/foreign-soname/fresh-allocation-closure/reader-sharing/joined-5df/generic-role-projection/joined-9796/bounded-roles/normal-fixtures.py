from pathlib import Path
import argparse,struct,hashlib,json
pa=argparse.ArgumentParser()
for s in ['apt','decoy','out']:pa.add_argument('--'+s,type=Path,required=True)
a=pa.parse_args();a.out.mkdir();meta={}
for name,pin,f in [('apt','83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01',a.apt),('decoy1541','dcfc793f4638d33940258b2de02777bc231b33cb6befafa0e12dbeb09333f8ac',a.decoy)]:
 src=f.read_bytes();assert hashlib.sha256(src).hexdigest()==pin
 sh=struct.unpack_from('<Q',src,40)[0];nn=struct.unpack_from('<H',src,60)[0]
 row,=[sh+s*64 for s in range(nn) if struct.unpack_from('<I',src,sh+s*64+4)[0]==6]
 pos,n=struct.unpack_from('<QQ',src,row+24)
 size,=[i+8 for i in range(pos,pos+n,16) if struct.unpack_from('<Q',src,i)[0]==10]
 for extent,width in [(592,1703),(528,1703),(528,1702),(528,1555),(512,1555)]:
  if extent==592: assert n==extent
  d=a.out/f'{name}-dynamic{extent}-strsz{width}';d.mkdir()
  data=bytearray(src);struct.pack_into('<Q',data,row+32,extent);struct.pack_into('<Q',data,size,width)
  s=d/'source';s.write_bytes(data);s.chmod(0o755)
  meta[d.name]={'sha':hashlib.sha256(data).hexdigest(),'request':'libc.so.6' if name=='apt' else 'GLIBCXX_3.4.32','dynamic_off':pos,'sh_size':row+32,'dt_strsz':size}
(a.out/'inputs.json').write_text(json.dumps(meta,indent=2)+'\n')
