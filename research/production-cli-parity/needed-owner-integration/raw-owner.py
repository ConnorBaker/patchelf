"""Discriminate POSIX byte operands at both version-provider readers and a live loader."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess

p = argparse.ArgumentParser(description=__doc__)
for k in ("parent", "candidate", "upstream", "fixture", "inspector", "out"):
    p.add_argument("--"+k, type=Path, required=True)
a=p.parse_args()
a.out.mkdir(exist_ok=False)
sha=lambda b:hashlib.sha256(b).hexdigest()
source=a.inspector.read_bytes()
assert sha(source)=="b61fba090d8180793e1004d2d59abb92d2dcf0e123e40e93a4762f75b8d294f6"
# The independent ELF reader returns hex here so a non-UTF-8 name can be represented exactly in JSON.
assert source.count(b"pool[i:end].decode()")==1
nodes=[n for n in ast.parse(source.replace(b"pool[i:end].decode()",b"pool[i:end].hex()")).body if isinstance(n,ast.FunctionDef) and n.name in ("u16","u64","inspect")]
ns={"struct":struct}
exec(compile(ast.Module(nodes,[]),"ELF byte reader","exec"),ns)
def obs(b):
    return ns["inspect"](b)[0]
def view(rs,mapping):
    return [(mapping.get(x["filename"],x["filename"]),x["revision"],x["aux"]) for x in rs]
def make_input(file,replaces):
    data=(a.fixture/file).read_bytes()
    for old,new in replaces:
        assert len(new)<=len(old) and data.count(old+b"\0")>=1
        data=data.replace(old+b"\0",new.ljust(len(old)+1,b"\0"))
    return data
alpha,beta,zebra,real,invalid=b'libalpha.so',b'libbeta.so',b'libzebra.so','�.so'.encode(),b'\xff.so'
samples=[
 ("colliding-text","original-consumer",[(alpha,invalid),(beta,real)],[(invalid,b"@new-\xfe")],invalid,real),
 ("plain-destination","original-consumer",[(alpha,invalid),(beta,real)],[(invalid,b"plain.so")],invalid,real),
 ("opposite-source","original-consumer",[(alpha,invalid),(beta,real)],[(real,b"@new-\xfe")],invalid,real),
 ("dual-raw-suffix","divergent-consumer",[(alpha,b'lib\xfflpha.so'),(zebra,b'lib\xfelpha.so')],[(b'lib\xfflpha.so',b'\xfflpha.so'),(b'lib\xfelpha.so',b'\xfelpha.so')],b'lib\xfflpha.so',beta),
]
records=[]
for label,file,rewrites,pairs,first,second in samples:
    src=a.out/(label+'.elf')
    original=make_input(file,rewrites);src.write_bytes(original);src.chmod(0o755)
    before=obs(original);wanted=dict(pairs);mapping={x.hex():y.hex() for x,y in pairs}
    world=a.out/(label+'-world');world.mkdir()
    for name,provider in [(wanted.get(first,first),alpha),(wanted.get(second,second),beta)]:
        (world/os.fsdecode(name)).symlink_to((a.fixture/'original'/os.fsdecode(provider)).resolve())
    for key,exe in [('parent',a.parent),('candidate',a.candidate),('upstream',a.upstream)]:
        for mode in (['flag','legacy'] if key!='upstream' and len(pairs)==1 else ['flag']):
            dest=a.out/(label+'-'+key+'-'+mode)
            cmd=([b'replace-needed',b'--output',os.fsencode(dest),*pairs[0],os.fsencode(src)] if mode=='legacy' else
                 [b'--output',os.fsencode(dest),*[v for pair in pairs for v in (b'--replace-needed',*pair)],os.fsencode(src)])
            result=subprocess.run([os.fsencode(exe),*cmd],capture_output=True,timeout=30)
            row={'case':label,'writer':key,'mode':mode,'status':result.returncode,'argv_pairs':[[x.hex(),y.hex()] for x,y in pairs],'source':sha(original)}
            if result.returncode==0:
                payload=dest.read_bytes();fresh=obs(payload)
                row.update(output=sha(payload),needed=fresh["needed"],runtime=[v["filename"] for v in fresh["runtime"]],section=[v["filename"] for v in fresh["section"]])
                matches=(fresh["needed"]==[mapping.get(x,x) for x in before["needed"]] and all(view(fresh[k],{})==view(before[k],mapping) for k in ['runtime','section']))
                row['matches_requested_meaning']=matches
                pr=subprocess.run([exe,'--print-needed',dest],capture_output=True)
                row['print_needed_stdout_hex']=pr.stdout.hex()
                row['flag_prints_emitted_bytes']=(pr.returncode==0 and pr.stdout==b''.join(bytes.fromhex(x)+b'\n' for x in fresh['needed']))
                if matches:
                    dest.chmod(0o755)
                    row['native_exit']=subprocess.run([dest],env={'PATH':os.defpath,'LC_ALL':'C','LD_BIND_NOW':'1','LD_LIBRARY_PATH':str(world)},capture_output=True,timeout=15).returncode
            else:row['error_hex']=result.stderr.replace(os.fsencode(src),b'$INPUT').replace(os.fsencode(dest),b'$OUTPUT').hex()
            assert src.read_bytes()==original
            records.append(row)
(a.out/'results.json').write_text(json.dumps(records,indent=2)+'\n')
