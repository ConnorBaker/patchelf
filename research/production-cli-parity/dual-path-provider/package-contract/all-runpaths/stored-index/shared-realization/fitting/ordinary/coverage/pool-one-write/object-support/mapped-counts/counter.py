import struct,subprocess,sys
from pathlib import Path
d=Path(sys.argv[1]).resolve()
subprocess.run(['cc','-x','c','-','-shared','-nostdlib','-fPIC','-Wl,--hash-style=gnu,--build-id=none,-rpath,$ORIGIN/','-o',str(d/'symbol.so')],input=b'int enrolled_word = 37;\n',check=True)
b=bytearray((d/'symbol.so').read_bytes()); off=struct.unpack_from('<Q',b,40)[0]; stride,num=struct.unpack_from('<HH',b,58)
p,=[off+i*stride for i in range(num) if struct.unpack_from('<I',b,off+i*stride+4)[0]==11]
print('SHT_DYNSYM',p,'size',struct.unpack_from('<Q',b,p+32)[0],'to 24')
struct.pack_into('<Q',b,p+32,24);(d/'short.so').write_bytes(b)
