"""Compare original-source joint Words with source-matched 391 VM/native grouped results."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import struct
import tempfile

here = Path(__file__).resolve().parent
p = argparse.ArgumentParser()
p.add_argument('lean', type=Path)
p.add_argument('product', type=Path)
p.add_argument('--record', action='store_true')
args = p.parse_args()
factory = here.parent/'cases.py'
saved = sys.argv
sys.argv = [str(factory)]
try:
    g = {'__file__': str(factory)}
    exec(factory.read_text().split('def events(text):')[0], g)
finally:
    sys.argv = saved
candidate = json.loads(gzip.decompress((here.parent/'commands.json.gz').read_bytes()))['candidate']
names = 'originalLinux stagedLinux headerLicensed samePlan fullFrame dividedHeader stagedPath retainedObjects'.split()
records = {}
with tempfile.TemporaryDirectory(prefix='osabi-words-') as tmp:
    d = Path(tmp)
    rows = []
    manifest = []
    controls = list(g['cases'])
    # Construct a source where two independent reads have the identical file interval.
    # The source path is one nonzero byte in both the linked and the mapped name role.
    batch = []
    for poolSize in (51,52):
        data = bytearray(g['split'])
        data[7] = 3
        prepare = g['prepare']
        hdr,ldyn,sz = prepare['roots'](data)
        progs = dict((r[0],r) for _,r in prepare['prog'](data))
        runtime = progs[2]
        sh = struct.unpack_from('<I',data,32)[0]
        linkedPool = struct.unpack_from('<I',data,sh+40*struct.unpack_from('<I',data,hdr+24)[0]+16)[0]
        _,_,ix = next(prepare['slots'](data,ldyn,sz))
        data[linkedPool+ix:linkedPool+ix+2] = bytes([3,0])
        for i in range(runtime[1],runtime[1]+runtime[4],8):
            k=struct.unpack_from('<I',data,i)[0]
            if not k:break
            value = {1:8,5:0x400000,10:poolSize,15:7,29:7}.get(k)
            if value is not None:struct.pack_into('<I',data,i+4,value)
        staged = bytearray(data); staged[7] = 0
        seen = lambda bs: {r:[x for k,x in vals if k in (15,29)] for r,vals in g['summary'](bs)['roles'].items()}
        assert seen(data)=={'linked':[chr(3)],'runtime':[chr(3)]}
        assert seen(staged)=={'linked':[chr(3)],'runtime':['']}
        key=f'mapped-pool-{poolSize}'
        argv=['--set-os-abi','sysv','--set-rpath',chr(3)]
        controls.append((key,'coincident',data,argv))
        at=d/(key+'.elf')
        dst=d/(key+'.dst')
        at.write_bytes(data)
        dst.write_bytes(b'sentinel')
        batch.append('\t'.join([key,*argv,'--output',str(dst),str(at)]))
    bp = d/'batch';bp.write_text('\n'.join(batch))
    actual = subprocess.run([args.lean,'--run',here.parent/'Batch.lean',bp],check=True,
             capture_output=True,text=True,env=dict(os.environ,LEAN_PATH=str(args.product)))
    for key,diag in zip(('mapped-pool-51','mapped-pool-52'),actual.stderr.split('CASE ')[1:],strict=True):
        assert key in diag and (d/(key+'.dst')).read_bytes()==b'sentinel' and 'STATUS 1' in actual.stdout
        candidate[key]=dict(status=1,stderr=diag.splitlines()[1:])
    for key, kind, original, argv in controls:
        if kind not in ['main','split','provider','watch','object7','object8','coincident']: continue
        if '--set-os-abi' not in argv or '--set-rpath' not in argv: continue
        target = argv[argv.index('--set-os-abi')+1]
        txt = argv[argv.index('--set-rpath')+1]
        if target=='unknown-abi' or txt not in ['/nonexistent',chr(3)]:continue
        if '--print-rpath' in argv:continue
        src = d/f'{len(rows)}.elf'
        out = d/f'{len(rows)}.out'
        src.write_bytes(original)
        rows.append((key,out))
        manifest.append('\t'.join([str(src),str({'sysv':0,'linux':3,'freebsd':9}[target]),
                                  str(int('--force-rpath' in argv)),str(out),txt]))
    inputs = d/'manifest'
    inputs.write_text('\n'.join(manifest))
    result = subprocess.run([args.lean,'--run',here/'Words.lean',inputs], check=True,
               capture_output=True,text=True,env=dict(os.environ,LEAN_PATH=str(args.product)))
    for (key,out),line in zip(rows,result.stdout.splitlines(),strict=True):
        numeric, why = line.split('\t')
        bits = list(map(int,numeric.split()))
        digest = hashlib.sha256(out.read_bytes()).hexdigest()
        rec = candidate[key]
        records[key] = dict(zip(names,map(bool,bits[:-1]),strict=True),tagWords=bits[-1],
                            rawDigest=digest,published=rec['status']==0,
                            exactPublished=rec.get('sha')==digest)
        if key.startswith('mapped-pool-'):
            assert why=='different original path spelling', why
            records[key].update(stagePlanError=why, diagnostic=rec['stderr'])
        assert rec['status'] or rec['sha']==digest, key
if args.record:
    (here/'results.json').write_text(json.dumps(records,sort_keys=True,indent=2)+'\n')
else:
    assert records == json.loads((here/'results.json').read_text())
print(f'{len(records)} joint source elections and complete original publication comparisons')
