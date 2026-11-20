"""Compare acceptance of a redundant, ABI-shaped SHT_SYMTAB_SHNDX on a cached executable."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess

def sections(b):
    off, = struct.unpack_from('<Q', b, 40)
    stride, count, shstr = struct.unpack_from('<HHH', b, 58)
    assert stride == 64
    rows = [list(struct.unpack_from('<IIQQQQIIQQ', b, off+64*i)) for i in range(count)]
    names = rows[shstr]
    pool = b[names[4]:names[4]+names[5]]
    return shstr, rows, [pool[s[0]:].split(b'\0',1)[0] for s in rows]

def add_table(b):
    b = bytearray(b)
    shstr, rows, names = sections(b)
    sym = names.index(b'.symtab')
    assert rows[sym][9] == 24 and rows[sym][5] % 24 == 0
    count = rows[sym][5] // 24
    r = rows[shstr]
    pool = b[r[4]:r[4]+r[5]]
    # This fixture ends with the string table and SHT. Pack both again rather
    # than leaving old copies as nonzero unowned holes in the source predicate.
    assert all(s[1] in (0,8) or s is r or s[4]+s[5] <= r[4] for s in rows)
    del b[r[4]:]
    b += pool + b'.symtab_shndx\0'
    r[5] = len(b) - r[4]
    b += bytes(-len(b) % 4)
    rows.append([len(pool),18,0,0,len(b),4*count,sym,0,4,4])
    b += bytes(4*count)
    b += bytes(-len(b) % 8)
    struct.pack_into('<Q', b, 40, len(b))
    struct.pack_into('<H', b, 60, len(rows))
    return b + b''.join(struct.pack('<IIQQQQIIQQ',*s) for s in rows)

def observation(raw):
    _, rows, names = sections(raw)
    i = names.index(b'.symtab')
    sym = rows[i]
    count = sym[5]//24
    ext, = [s for s in rows if s[1]==18]
    assert ext[4]%4==0 and ext[5:]==[count*4,i,0,4,4] and raw[ext[4]:ext[4]+count*4]==bytes(count*4)
    tab = rows[sym[6]]
    pool = raw[tab[4]:tab[4]+tab[5]]
    main = []
    for ordinal in range(count):
        name,info,other,section,value,size = struct.unpack_from('<IBBHQQ',raw,sym[4]+ordinal*24)
        assert section != 65535
        if pool[name:].split(b'\0',1)[0]==b'main':
            main.append([ordinal,section,names[section].decode(),value,size])
    assert len(main)==1 and main[0][2]=='.text'
    return dict(main=main[0],symtab=i,count=count)

p = argparse.ArgumentParser(description=__doc__)
for key in ('fixture','out','writer','lean','older-runner','newer-runner'):
    p.add_argument('--'+key,type=Path,required=True)
for key in ('older-path','newer-path'): p.add_argument('--'+key,required=True)
a = p.parse_args()
out = a.out.resolve();out.mkdir(parents=True,exist_ok=False)
fixture = a.fixture.resolve()
read = lambda f:(out/f).read_bytes()
sha = lambda b:hashlib.sha256(b).hexdigest()
def run(cmd,more=None,ok=True):
    return subprocess.run(list(map(str,cmd)),cwd=out,text=True,capture_output=True,check=ok,
                          env={'PATH':os.environ['PATH']}|(more or {}))
source = add_table((fixture/'canonical/input.elf').read_bytes())
(out/'input.elf').write_bytes(source);(out/'input.elf').chmod(0o755)
(out/'old').write_bytes(b'libalpha.so');(out/'new').write_bytes(b'alpha.so')
receipt = dict(base_sha256=sha((fixture/'canonical/input.elf').read_bytes()),source=sha(source),
               source_role=observation(source),writer=sha(a.writer.resolve().read_bytes()))
for label,runner,paths in [('old',a.older_runner,a.older_path),('new',a.newer_runner,a.newer_path)]:
    target=out/(label+'.elf');target.write_bytes(b'sentinel')
    result=run([a.lean.resolve(),runner.resolve()],{'NEEDED_INPUT':'input.elf','NEEDED_OLD':'old',
        'NEEDED_NEW':'new','NEEDED_OUTPUT':target.name,'LEAN_PATH':paths},ok=False)
    receipt[label]=result.returncode
    if label=='old':
        assert result.returncode!=0 and 'cache metadata' in result.stdout+result.stderr and target.read_bytes()==b'sentinel'
    else:
        assert result.returncode==0, (result.stdout,result.stderr)
exe=a.writer.resolve()
run([exe,'--replace-needed','libalpha.so','alpha.so','--output','output.elf','input.elf'])
dst=read('output.elf');assert dst==read('new.elf');receipt.update(output=sha(dst),output_role=observation(dst))
assert receipt['output_role']['main']==receipt['source_role']['main']
for file,world in [('input.elf','before'),('output.elf','after')]:
    run([exe,'validate',file])
    run([out/file],{'LD_LIBRARY_PATH':str(fixture/world),'LD_BIND_NOW':'1'})
receipt['validate_exit']=[0,0];receipt['native_exit']=[0,0]
(out/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(out/'receipt.json')
