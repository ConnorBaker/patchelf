"""Prepare hash-pinned package guests in an existing suite stage."""
import gzip,json,os,shutil,subprocess,sys
from pathlib import Path
d,r=map(lambda x:Path(x).resolve(),sys.argv[1:3])
q=r/'research/production-cli-parity/foreign-official-mips-pages/osabi-path/nonmips/composed-i386';n=q/'on-d9e9/retained-names/imports/combined/native'
rel=q/'source-assessment/direct-construction/normal-product/semantic-stage/unversioned-dso/relative-only'
base=Path.home()/'.cache/patchelf-research/retired-experiments/suite-native-parents-20261120'
subprocess.run([sys.executable,base/'recover.py',d/'kit','usr/bin/qemu-i386-static','cross-i386/prefix/usr/i686-linux-gnu/lib/libc.so.6','cross-i386/prefix/usr/i686-linux-gnu/lib/ld-linux.so.2','cross-i386/prefix/usr/bin/i686-linux-gnu-as','cross-i386/prefix/usr/bin/i686-linux-gnu-ld','cross-i386/prefix/usr/bin/i686-linux-gnu-ld.bfd','cross-i386/prefix/usr/lib/aarch64-linux-gnu'],check=True)
shutil.copytree(d/'kit/cross-i386/prefix/usr',d/'usr',symlinks=True);shutil.copy2(d/'kit/usr/bin/qemu-i386-static',d/'usr/bin/')
plain=d/'plain';plain.mkdir()
for f in (n/'unversioned').glob('*.gz'):(plain/f.stem).write_bytes(gzip.decompress(f.read_bytes()))
(plain/'app').chmod(0o755);shutil.copy2(d/'usr/i686-linux-gnu/lib/ld-linux.so.2',plain)
i=d/'inputs';shutil.copytree(plain,i);(i/'ld-linux.so.2').unlink()
shutil.copy2(d/'up/tests/no-rpath-prebuild/no-rpath-i386',i/'versioned')
import struct
b=(i/'libconsumer.so').read_bytes();ph=struct.unpack_from('<I',b,28)[0];size,count=struct.unpack_from('<HH',b,42);row,=[struct.unpack_from('<8I',b,ph+k*size) for k in range(count) if struct.unpack_from('<I',b,ph+k*size)[0]==2];at,width=row[1],row[4];assert struct.unpack_from('<I',b,at)[0]==29 and b[at+width-8:at+width]==bytes(8)
(i/'absent.so').write_bytes(b[:at]+b[at+8:at+width]+bytes(8)+b[at+width:])
shutil.copytree(i,d/'oldinputs');(d/'expected').mkdir();shutil.copy2(rel/'public.json',d/'expected')
(d/'candidate').symlink_to(d/'product/lean/.lake/build/bin/patchelf')
