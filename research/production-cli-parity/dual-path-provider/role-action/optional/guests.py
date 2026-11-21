from pathlib import Path
import runpy,struct
def guests(root,provider):
 p=runpy.run_path(str(provider))
 lib,soname=p['build_package'](root)
 b=lib.read_bytes()
 for first,last in [(15,29),(29,15)]:
  (root/f'{first}-{last}.so').write_bytes(p['install_both'](b,first,last))
 rows,pool=p['dynamic'](b)
 for tag,key in [(1,'unread-needed'),(29,'unread-path')]:
  out=bytearray(b)
  off=next(pos for pos,k,v in rows if k==tag)
  poolsize=next(v for pos,k,v in rows if k==10)
  struct.pack_into('<Q',out,off+8,poolsize)
  (root/(key+'.so')).write_bytes(out)
 out=bytearray(b)
 off=next(pos for pos,k,v in rows if k==29)
 struct.pack_into('<Q',out,off,21)
 (root/'absent.so').write_bytes(out)
if __name__=='__main__':guests(Path.cwd(),Path('provider.py'))
