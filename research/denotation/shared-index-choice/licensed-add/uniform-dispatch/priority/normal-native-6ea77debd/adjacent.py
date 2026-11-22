from paired import *
import runpy,struct
rdr=runpy.run_path(str(r/'research/denotation/shared-index-choice/reached/replay.py'));u=r/'research/denotation/shared-index-choice/licensed-add/uniform-dispatch';w=d/'term';src=w/'terminal-pht-file';b=bytearray(src.read_bytes());s=rdr['FIX']['sections'](b);st=s['.symtab'][2];sec=s['.bss'][0];table=struct.unpack_from('<Q',b,40)[0];struct.pack_into('<Q',b,table+64*sec+32,2);hits=0
for at in range(st[4],st[4]+st[5],st[9]):
 if struct.unpack_from('<HQQ',b,at+6)==(sec,128,1) and (b[at+4]&15)==1:struct.pack_into('<Q',b,at+16,2);hits+=1
assert hits==1;wide=w/'terminal-pht-two';wide.write_bytes(b)
z={}
for nm,src,args in [('wide',wide,[]),('bare',src,[]),('debug',src,['--debug']),('print',src,['--print-rpath']),('no-sort',src,['--no-sort']),('forced',src,['--force-rpath'])]:
 row={'original':suite.digest(src),'originalLive':sp.check_output([sys.executable,'-IS',u/'priority/live.py',src],text=True).strip(),'argv':[*args,'--add-rpath','x','--output','$OUT','$SOURCE'],'outcomes':{}};z[nm]=row
 for lab,exe in [('a2d8',d/'a2d8'),('c4',selected),('candidate',ed),('upstream',kit.REFERENCE)]:
  dst=w/(nm+'-'+lab+'.out');dst.write_bytes(b'sentinel');dst.chmod(0o640);st=dst.stat()
  q=sp.run([exe,*args,'--add-rpath','x','--output',dst,src],capture_output=True,text=True)
  x={'rc':q.returncode,'sha':suite.digest(dst),'stdout':q.stdout.replace(str(w),'$TEMP'),'stderr':q.stderr.replace(str(w),'$TEMP')};row['outcomes'][lab]=x
  if q.returncode:x['preserved']=dst.read_bytes()==b'sentinel' and dst.stat().st_mtime_ns==st.st_mtime_ns and dst.stat().st_mode==st.st_mode
  else:x['live']=sp.check_output([sys.executable,'-IS',u/'priority/live.py',dst],text=True).strip()
put('adjacent.json.gz',z)
