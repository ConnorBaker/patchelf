from paired import *
import struct,runpy
expected=load(d/'expected.json');u=r/'research/denotation/shared-index-choice/licensed-add/uniform-dispatch';fix=runpy.run_path(str(u.parent.parent/'reached/replay.py'));w=d/'term';z={}
for name,v in expected.items():
 arg='x';f=w/name
 if name.startswith(('client.so','path')):
  kind,entry,hide,*wide=name.split('-');src=d/'watches'/(kind+'-'+('976' if entry=='True' else '0')+'-'+str(int(hide=='True')));b=bytearray(src.read_bytes())
  if wide:
   ss=fix['FIX']['sections'](b)
   for key in ['.symtab','.dynsym']:
    st=ss[key][2];names=next(hh[4] for i,_,hh in ss.values() if i==st[6])
    for at in range(st[4],st[4]+st[5],st[9]):
     s=names+struct.unpack_from('<I',b,at)[0]
     if b[s:b.index(0,s)]==b'watch':struct.pack_into('<Q',b,at+16,2);break
    else:raise AssertionError(key)
  f.write_bytes(b)
 if name=='uniform-high':arg='missing'
 dst=w/('gate-'+name);dst.write_bytes(b'sentinel');dst.chmod(0o640);pre=dst.stat();srcsha=suite.digest(f);p=sp.run([ed,'--add-rpath',arg,'--output',dst,f],capture_output=True,text=True);res={'rc':p.returncode,'source':srcsha,'arg':arg,'sha':suite.digest(dst),'stdout':p.stdout,'stderr':p.stderr}
 assert not p.stdout and p.returncode==v[0] and srcsha==suite.digest(f),name
 if p.returncode:
  res['preserved']=dst.read_bytes()==b'sentinel' and pre.st_mtime_ns==dst.stat().st_mtime_ns and pre.st_mode==dst.stat().st_mode;assert res['preserved'] and p.stderr.strip()==v[1],name
 else:
  guest=sp.check_output([sys.executable,'-IS',u/'priority/live.py',dst],text=True).strip();res['live']=guest
  assert res['sha']==v[1] and dst.stat().st_size==v[2] and ' '.join(guest.split()[:3])==v[3],(name,res,v)
 z[name]=res
put('gate.json.gz',z)
