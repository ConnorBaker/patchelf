import sys,subprocess,hashlib,os,shutil,json
from pathlib import Path
out,cli,fixtures,guest,sysroot,repo,ppc,need=map(Path,sys.argv[1:])
out.mkdir()
run=lambda *args:subprocess.run(args,cwd=out,capture_output=True,timeout=20)
digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
record={}
shutil.copytree(fixtures/'a',out/'a')
(out/'xx').mkdir()
for name in (b'aaa',b'bbb',b'\xffbb'):
 (out/'xx'/os.fsdecode(name)).symlink_to(need/'provider.so')
for f,old,new in [('raw',b'xx/aaa',b'xx/\xffbb'),('different-indices',b'libchoice.so',b'other.so'),('index',b'xx/aaa',b'xx/bbb'),('nominal',b'libchoice.so',b'other.so'),('shadow',b'libchoice.so',b'other.so')]:
 src=need/'base-alias.source' if f=='raw' else fixtures/(f+'.source')
 target=out/(f+'.edited')
 if f=='index':
  bname=out/'xx/bbb'
  if not bname.exists(): bname.symlink_to(need/'provider.so')
 shutil.copy2(src,out/(f+'.src'));src=out/(f+'.src');before=digest(src)
 assert run(cli,'--replace-needed',old,new,'--output',target,src).returncode==0
 query=run(cli,'--print-needed',target).stdout
 assert query==new+b'\n'
 statuses=[run(guest,'-L',sysroot,p).returncode for p in [src,target]]
 assert digest(src)==before
 record[f]=dict(source=before,output=digest(target),printed=query.hex(),guests=statuses)
assert [record[k]['guests'] for k in ('raw','different-indices','index','nominal','shadow')]==[[35,35],[35,88],[9,9],[35,88],[35,88]]
data=bytearray((repo/'tests/endianness/ppc64/main').read_bytes());assert data[0x380:0x390].hex()=='4e800020000000000000000000000000'
data[0x380:0x390]=bytes.fromhex('380000013860002a4400000200000000')
src=out/'ppc-source';src.write_bytes(data);src.chmod(0o755);dst=out/'ppc-edited'
assert run(cli,'--replace-needed','libtest.so','test.so','--output',dst,src).returncode==0
ld=ppc/'adelie/lib/ld-musl-powerpc64.so.1';qemu=ppc/'usr/bin/qemu-ppc64-static'
observe=lambda:[run(qemu,ld,'--library-path',out,f).returncode for f in (src,dst)]
statuses=[observe()];shutil.copyfile(repo/'tests/endianness/ppc64/libtest.so',out/'libtest.so')
statuses.append(observe());(out/'libtest.so').rename(out/'test.so');statuses.append(observe())
assert statuses==[[127,127],[42,127],[127,42]]
record['ppc']=dict(source=digest(src),output=digest(dst),guests=statuses)
print(json.dumps(record,indent=2))
