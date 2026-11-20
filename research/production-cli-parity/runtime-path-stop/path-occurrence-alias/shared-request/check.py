"""Compare two real editors on independently produced alias/provider sources."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess


def run(args):
    proc = subprocess.run(args, capture_output=True, timeout=12)
    return [proc.returncode, proc.stdout.hex(), proc.stderr.hex()]


def digest(value):
    return hashlib.sha256(value).hexdigest()


def duplicate_dynamic(src):
    data = bytearray(src.read_bytes())
    base, = struct.unpack_from('<Q', data, 40)
    stride, count, names = struct.unpack_from('<HHH', data, 58)
    sections = [base + i * stride for i in range(count)]
    owner = next(i for i in sections if struct.unpack_from('<I', data, i+4)[0] == 6)
    spare = next(i for i in sections if struct.unpack_from('<I', data, i+4)[0] == 2)
    data[spare+4:spare+stride] = data[owner+4:owner+stride]
    return data


def numbered_sources(fixtures, work):
    work.mkdir()
    for sub in ('one','two','new'):
        (work/sub).symlink_to((fixtures/sub).resolve(), target_is_directory=True)
    base = (fixtures/'ordinary').read_bytes()
    start, = struct.unpack_from('<Q',base,40)
    stride, count = struct.unpack_from('<HH',base,58)
    sections = [struct.unpack_from('<IIQQQQIIQQ',base,start+i*stride) for i in range(count)]
    table, = [s for s in sections if s[1]==6]
    rows = [(p,*struct.unpack_from('<QQ',base,p)) for p in range(table[4],table[4]+table[5],16)]
    first,_,value = next(r for r in rows if r[1]==29)
    _,_,second = next(r for r in rows if r[1]==14)
    stop = next(r[0] for r in rows if r[1]==0)
    assert stop+32 <= table[4]+table[5]
    for x in (15,29):
        for y in (15,29):
            data = bytearray(base)
            struct.pack_into('<QQ',data,first,x,value)
            struct.pack_into('<QQ',data,stop,y,second)
            target=work/f'app-{x}-{y}'
            target.write_bytes(data)
            target.chmod(0o755)
    return work


def main():
    p = argparse.ArgumentParser()
    for key in ('prior', 'candidate', 'alias', 'out'):
        p.add_argument('--'+key, type=Path, required=True)
    p.add_argument('--providers',type=Path)
    a = p.parse_args()
    a.out.mkdir()
    a.providers = a.providers or numbered_sources(a.alias, a.out/'source')
    entries = []
    for fixtures, files in [(a.alias, [f'{role}-{share}' for role in ('inactive','soname')
                                      for share in ('shared','disjoint')]),
                            (a.providers, [f'app-{x}-{y}' for x in (15,29) for y in (15,29)])]:
        for name in files:
            src = fixtures/name
            work = a.out/name
            work.mkdir()
            for sub in ('one','two','new'):
                (work/sub).symlink_to((fixtures/sub).resolve(), target_is_directory=True)
            operand = work/'operand'
            operand.write_bytes(b'$ORIGIN/new\0tail')
            for op, args in [
                ('set', ['--set-rpath', b'$ORIGIN/new']), ('force', ['--force-rpath','--set-rpath', b'$ORIGIN/new']),
                ('long', ['--set-rpath',b'$ORIGIN/new:'+b'x'*72]), ('empty', ['--set-rpath',b'']),
                ('nul', ['--set-rpath', b'@'+os.fsencode(operand)]), ('raw', ['--set-rpath', b'$ORIGIN/\xff']),
                ('append', ['--add-rpath', b'$ORIGIN/new'])]:
                sides=[]
                for editor in (a.prior,a.candidate):
                    dst=work/'output'
                    dst.write_bytes(b'sentinel')
                    dst.chmod(0o755)
                    command=run([editor,*args,'--output', dst,src])
                    blob=dst.read_bytes()
                    result=dict(command=command, file=digest(blob))
                    if command[0]==0:
                        result['query']=run([editor,'--print-rpath',dst])
                        result['guest']=run([dst])
                        after=work/'converted'
                        after.write_bytes(b'sentinel')
                        after.chmod(0o755)
                        result['next']=run([editor,'--force-rpath','--set-rpath',b'$ORIGIN/new','--output',after,dst])
                        result['followFile']=digest(after.read_bytes())
                        if result['next'][0]==0:
                            result['followGuest']=run([after])
                    sides.append(result)
                assert sides[0]==sides[1], (name,op,sides)
                entries.append([name,op,digest(src.read_bytes()),sides[0]])
    test=a.out/'two-linked-owners'
    test.write_bytes(duplicate_dynamic(a.alias/'soname-disjoint'))
    challenge=[]
    for arg in (b'/s', b'/' + 90*b'x'):
        for editor in (a.prior,a.candidate):
            out=a.out/'challenge.out'
            out.write_bytes(b'sentinel')
            challenge.append([len(arg),run([editor,'--set-rpath',arg,'--output',out,test]), digest(out.read_bytes())])
    (a.out/'results.json').write_text(json.dumps(dict(
        editors=[digest(f.read_bytes()) for f in (a.prior,a.candidate)],entries=entries,challenge=challenge),indent=2)+'\n')


if __name__=='__main__':
    main()
