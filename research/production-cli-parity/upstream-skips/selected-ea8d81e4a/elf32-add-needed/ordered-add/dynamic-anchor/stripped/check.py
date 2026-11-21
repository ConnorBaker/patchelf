"""Run from a directory holding the operands, results, providers and recovered guest kit."""
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess

def describe(name):
    b = Path(name).read_bytes()
    sections = list(struct.iter_unpack('<10I', b[int.from_bytes(b[32:36], 'little'):][:40*int.from_bytes(b[48:50], 'little')]))
    shnames = sections[int.from_bytes(b[50:52], 'little')]
    def string(section, pos):
        start = section[4] + pos
        return b[start:b.index(0, start, section[4]+section[5])]
    text, = [s for s in sections if string(shnames,s[0]) == b'.text']
    dyn, = [i for i,s in enumerate(sections) if string(shnames,s[0]) == b'.dynamic']
    symbol = []
    for s in sections:
        if s[1] not in (2,11):
            continue
        for n, v, _, _, _, shndx in struct.iter_unpack('<3IBBH', b[s[4]:s[4]+s[5]]):
            if string(sections[s[6]],n) == b'_DYNAMIC':
                symbol.append([s[1],v,shndx==dyn])
    i = text[4] + 0x08001491 - text[3]
    assert b[i:i+5] == bytes.fromhex('ba b0 25 00 08')
    return dict(size=len(b),sha=hashlib.sha256(b).hexdigest(),text=hashlib.sha256(b[text[4]:text[4]+text[5]]).hexdigest(),code=b[i:i+5].hex(),sourceAnchorSymbol=symbol,hasSymtab=any(s[1]==2 for s in sections))

def run():
    inputs = ['client','debug','unneeded','stripped']
    result = {n:describe(n) for n in inputs+['client.out','stripped.out']}
    assert len({entry['text'] for entry in result.values()})==1
    assert [bool(result[n]['sourceAnchorSymbol']) for n in inputs]==[True,True,False,False]
    assert result['stripped']['sha']=='30b16d25f1b1dad852a184da098def8136f19fdc26eb0c5b11370d5533237995'
    assert result['stripped.out']['sha']=='3cc18b4cadd42a520f3687f69d83f7de87b7ea5f85d462bb4fc465eacb64d1a3'
    lib=Path('kit/cross-i386/prefix/usr/i686-linux-gnu/lib').resolve()
    for name in result:
        changed=name.endswith('.out')
        runs=[]
        for eager in [False,True]:
            for withdrawn in ['', 'libfoo.so','libbar.so']:
                if withdrawn: Path(withdrawn).rename('withdrawn')
                try:
                    env={'LC_ALL':'C','PATH':os.defpath}
                    if eager: env['LD_BIND_NOW']='1'
                    cmd=['kit/usr/bin/qemu-i386-static',lib/'ld-linux.so.2','--inhibit-cache','--library-path',str(Path.cwd())+':'+str(lib),Path(name).resolve()]
                    p=subprocess.run(cmd,env=env,capture_output=True,text=True,timeout=10)
                finally:
                    if withdrawn: Path('withdrawn').rename(withdrawn)
                if withdrawn and changed: assert p.returncode==127 and withdrawn in p.stderr,(name,p)
                else: assert (p.returncode,p.stdout)==(0,'_DYNAMIC libc.so.6\nPT_DYNAMIC '+('libfoo.so ' if changed else '')+'libc.so.6\n'),(name,p)
                runs.append([eager,withdrawn,p.returncode,p.stdout])
        result[name]['runs']=runs
    return result
if __name__=='__main__': print(json.dumps(run(),indent=2))
