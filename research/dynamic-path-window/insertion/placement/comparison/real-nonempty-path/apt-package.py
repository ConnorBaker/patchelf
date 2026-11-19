#!/usr/bin/env python3
"""Verify fixed real apt output before benign native package lookup/version. No editing or package installation."""
import argparse,hashlib,json,pathlib,shutil,struct,subprocess,re
p=argparse.ArgumentParser(description=__doc__);p.add_argument('--source',required=True,type=pathlib.Path);p.add_argument('--target',required=True,type=pathlib.Path);p.add_argument('--library',required=True,type=pathlib.Path);p.add_argument('--package',required=True,type=pathlib.Path);p.add_argument('--out',required=True,type=pathlib.Path);a=p.parse_args();sha=lambda x:hashlib.sha256(x.read_bytes()).hexdigest()
assert sha(a.source)=='83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01';assert sha(a.target)=='a08d891d9f421b443a55a17d67090169c56a760787b10c40d98a919b69e50886';assert sha(a.library)=='2b7844823f2efd1e4bac6fe66d009bd6ecd1b0046b3278ad4ce41938dc28cea2'
b=a.source.read_bytes();expected=bytearray(b);expected[3707:3719]=b'$ORIGIN/lib'+bytes(1);at=64480
while struct.unpack_from('<Q',b,at)[0]:at+=16
expected[at:at+16]=struct.pack('<QQ',29,1691);assert a.target.read_bytes()==expected
ph=struct.unpack_from('<Q',b,32)[0];st,n=struct.unpack_from('<HH',b,54);ips=[r for i in range(n) if (r:=struct.unpack_from('<IIQQQQQQ',b,ph+i*st))[0]==3];assert len(ips)==1;r=ips[0];interp=b[r[2]:r[2]+r[5]].rstrip(bytes(1)).decode()
d=a.package.resolve();d.mkdir();(d/'bin/lib').mkdir(parents=True)
for name in ['home','cache','config']:(d/name).mkdir()
for source,dest in [(a.source,d/'bin/apt-before'),(a.target,d/'bin/apt'),(a.library,d/'bin/lib/libapt-private.so.0.0')]:shutil.copyfile(source,dest)
for name in ['apt-before','apt']:(d/'bin'/name).chmod(0o700)
env={'PATH':'/usr/bin:/bin','LANG':'C','LC_ALL':'C','HOME':str(d/'home'),'XDG_CACHE_HOME':str(d/'cache'),'XDG_CONFIG_HOME':str(d/'config')};rows=[];private=d/'bin/lib/libapt-private.so.0.0'
for name in ['apt-before','apt']:
 for op,cmd in [('lookup',[interp,'--list',str(d/'bin'/name)]),('version',[str(d/'bin'/name),'--version'])]:
  r=subprocess.run(cmd,env=env,capture_output=True,text=True,timeout=15);assert r.returncode==0 and not r.stderr;row={'file':name,'operation':op,'command':cmd,'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr}
  if op=='lookup':
   line=next(x for x in r.stdout.splitlines() if re.match(r'\s*libapt-private.so.0.0\s+=>',x));q=pathlib.Path(line.split('=>',1)[1].strip().split(' (0x',1)[0]);assert sha(q)==sha(private);assert(q.resolve()==private)==(name=='apt');row.update(selected=str(q),realpath=str(q.resolve()),sha256=sha(q),device=q.stat().st_dev,inode=q.stat().st_ino)
  else:assert r.stdout=='apt 2.8.4 (arm64)\n'
  rows.append(row)
with a.out.open('x')as f:json.dump(rows,f,indent=2);f.write('\n')
print('four native package controls PASS')
