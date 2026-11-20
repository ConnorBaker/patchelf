"""Replay the source-only runtime VERNEED name and record controls."""
import argparse
import hashlib
import json
import os
import struct
import subprocess
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
def digest(data):
    return hashlib.sha256(data).hexdigest()

def main():
    p = argparse.ArgumentParser(__doc__)
    for name in ('sdk','product','imports','cli','lib','out'):
        p.add_argument('--'+name, type=Path, required=True)
    args = p.parse_args()
    out = args.out.resolve()
    out.mkdir(exist_ok=False, parents=True)
    product = args.product.resolve()
    imports = args.imports.resolve()
    lean = args.sdk.resolve() / 'bin/lean'
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[imports, product/'.lake/build/lib/lean',
                      product/'.lake/packages/Cli/.lake/build/lib/lean'])))
    probe = HERE/'Probe.lean'
    expected = json.loads((HERE/'expected.json').read_text())
    commands = {}
    summary = {}
    def run(key, path):
        request = HERE/(key.split('-')[0]+'.request')
        argv = [str(lean),'-j1','-DwarningAsError=true','--run',str(probe),str(path),str(request)]
        result = subprocess.run(argv, env=env, cwd=HERE, capture_output=True)
        (out/(key+'.tsv')).write_bytes(result.stdout)
        (out/(key+'.stderr')).write_bytes(result.stderr)
        commands[key] = argv
        result.check_returncode()
        rows = [line.split('\t') for line in result.stdout.decode().splitlines()]
        assert rows and all(len(row)==15 for row in rows)
        roles = {tuple(row[:2]) for row in rows}
        assert len(roles)==10 and all(row[14]=='true' for row in rows)
        words = sorted({(int(r[13]),int(r[8])-int(r[7])+1) for r in rows})
        assert len(words)==1
        value = {'source_sha256':digest(path.read_bytes()),'request_sha256':digest(request.read_bytes()),
                 'rows_sha256':digest(result.stdout),'rows':len(rows),'roles':len(roles),
                 'fields':dict(Counter(r[2] for r in rows)),'slot':[int(rows[0][7]),int(rows[0][8])],
                 'physical_word':list(words[0]),'overlap':dict(Counter(r[10] for r in rows)),
                 'nameOK':dict(Counter(r[11] for r in rows)),
                 'namesOK':dict(Counter(next(r[12] for r in rows if tuple(r[:2])==role) for role in roles)),
                 'recordsOK':dict(Counter(next(r[14] for r in rows if tuple(r[:2])==role) for role in roles))}
        assert value==expected[key],f'{key}: result differs from recorded evidence'
        summary[key] = value
        return rows

    with ThreadPoolExecutor(2) as pool:
        cli = pool.submit(run, 'cli', args.cli.resolve())
        lib = pool.submit(run, 'lib', args.lib.resolve())
        rows, _ = cli.result(), lib.result()
    for field, delta in [(8,-1),(8,0),(4,-1)]:
        row = next(r for r in rows if r[2]==str(field))
        pos = int(row[4])+field
        data = bytearray(args.cli.read_bytes())
        assert data[:6]==b'\x7fELF\x02\x01'
        assert struct.unpack_from('<I',data,pos)[0]==int(row[5])
        struct.pack_into('<I',data,pos,int(row[8])+delta)
        key = f'cli-field{field}-end{delta}'
        path = out/(key+'.elf')
        path.write_bytes(data)
        run(key,path)
        assert summary[key]['namesOK']==({'true':10} if delta==0 else {'false':10})
        assert summary[key]['overlap']['true']==10
    (out/'results.json').write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n')
    (out/'commands.json').write_text(json.dumps(commands,indent=2,sort_keys=True)+'\n')
    print('Verified five source cases and 50 runtime role occurrences.')
if __name__=='__main__':
    main()
