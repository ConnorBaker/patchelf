"""Replay the original fitting proof and run the additional original cleanup checks."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
source_digest = 'f46e9a5ea90dd134406a04ff0b7004383317583527d68705c18660ccda1b16ab'

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def run(*args, **kwargs):
    return subprocess.run(args, check=True, **kwargs)

def build_and_check(root, parent, bash):
    paths = [root, *parent]
    env = os.environ | {'LEAN_PATH': os.pathsep.join(map(str, paths))}
    frozen = json.loads((parent[0]/'verified-bindings.json').read_text())
    assert sha(here/'CleanupSource.lean') == source_digest
    for name in ['CleanupSource','OrdinaryCleanup','InspectCleanup']:
        shutil.copyfile(here/(name+'.lean'),root/(name+'.lean'))
    new = {}
    for name in ['CleanupSource','OrdinaryCleanup','InspectCleanup']:
        f = root/(name+'.lean')
        run('lean','-DwarningAsError=true','-o',f.with_suffix('.olean'),f.name,cwd=root,env=env)
        deps = subprocess.check_output(['lean','--deps',f.name],env=env,cwd=root,text=True).splitlines()
        direct = ['.'.join(Path(x).relative_to(p).with_suffix('').parts) for x in deps for p in paths if Path(x).is_relative_to(p)]
        for d in direct:
            if d in new:
                continue
            src = Path(*d.split('.')).with_suffix('.lean')
            hits = [p/src for p in parent if (p/src).is_file()]
            assert len(hits)==1 and sha(hits[0])==frozen[d]['source'] and sha(hits[0].with_suffix('.olean'))==frozen[d]['olean'],d
        new[name] = {'source':sha(f), 'olean':sha(f.with_suffix('.olean')), 'lines':len(f.read_bytes().splitlines()), 'deps':direct}
        run('leanchecker',name,env=env,cwd=root)
    ledger = frozen | new
    def closure(name):
        selected = set()
        def add(n):
            if n not in selected:
                selected.add(n)
                for d in ledger[n]['deps']:
                    add(d)
        add(name)
        return [len(selected), sum(ledger[n]['lines'] for n in selected), sum(len(ledger[n]['deps']) for n in selected)]
    for n in ['Joined','SourceBound','OrdinaryCleanup','InspectCleanup']:
        print(n,closure(n),flush=True)
    print('new bindings',json.dumps(new,sort_keys=True),flush=True)

    def observed(*args):
        proc = run('lean','--run',root/'InspectCleanup.lean',*args,env=env,cwd=root,text=True,capture_output=True)
        print(proc.stdout.rstrip(),flush=True)
        return proc.stdout
    new_bash = root/'new-bash'
    spelling = '$ORIGIN/../lib'
    assert sha(bash) == '7645d8a9d01ee94760f41a829ed77efd1fc248ad8ce55c5f4cc326761710d519'
    observed('qualify',bash,spelling,new_bash)
    assert sha(new_bash) == 'dca3b4cc230c49e5d4554878ae26955794772363e3dc6507ec4eae79af65b7fc'
    print('case', 'bash', sha(bash), sha(new_bash), spelling.encode().hex(), flush=True)
    state = observed('inspect',bash,spelling,new_bash)
    assert 'supported=false bounded=false' in state and 'cleanupOK=true same=true checkOK=true finishOK=true finishSame=true' in state
    broken = root/'not-elf'
    broken.write_bytes(b'')
    print('case', 'empty candidate', sha(bash), sha(broken), spelling.encode().hex(), flush=True)
    state = observed('inspect',bash,spelling,broken)
    assert 'cleanupOK=false same=true checkOK=false finishOK=false finishSame=false' in state

    # A normal, compact GNU-ld DSO with a separately stored spelling. Giving the
    # original path row that index frees the old pool bytes for genuine cleanup.
    def extent_case(extent):
        code, so = root/'export.c', root/'original.so'
        pad = ('int '+'A'*(extent-12)+'(void) { return 0; }') if extent>11 else ''
        code.write_text('int Z(void) { return 37; }\n'+pad+'\n')
        run('cc','-shared','-nostdlib','-fPIC','-Wl,--build-id=none','-Wl,--hash-style=both','-Wl,-rpath,XFORMER',code,'-o',so)
        b = bytearray(so.read_bytes())
        assert b[:6] == b'\x7fELF\x02\x01' and struct.unpack_from('<H',b,18)==(183,)
        start = struct.unpack_from('<Q',b,40)[0]
        stride,count = struct.unpack_from('<HH',b,58)
        sections = [start+i*stride for i in range(count)]
        dyn, = [i for i in sections if struct.unpack_from('<I',b,i+4)==(6,)]
        at,n = struct.unpack_from('<QQ',b,dyn+24)
        pool = sections[struct.unpack_from('<I',b,dyn+40)[0]]
        base,size = struct.unpack_from('<QQ',b,pool+24)
        assert size==extent,(size,extent)
        strings = bytes(b[base:base+size]); index = strings.index(b'Z\x00')
        row, = [i for i in range(at,at+n,16) if struct.unpack_from('<Q',b,i)==(29,)]
        old_at = struct.unpack_from('<Q',b,row+8)[0]
        assert strings[old_at:old_at+8]==b'XFORMER\x00'
        struct.pack_into('<QQ',b,row,15,index)
        proposal = root/'retagged.so'; proposal.write_bytes(b)
        print('case', 'pool-'+str(size), sha(so), sha(proposal), '5a', flush=True)
        state = observed('inspect',so,'Z',proposal)
        if size>512:
            assert 'supported=true bounded=false' in state and 'cleanupOK=true same=true checkOK=true finishOK=true finishSame=true' in state
            return
        assert 'supported=true bounded=true' in state and 'cleanupOK=true same=false checkOK=true finishOK=true finishSame=false' in state
        observed_changes = [tuple(map(int,line.split()[1:])) for line in state.splitlines() if line.startswith('changed ')]
        expected_changes = [(base+old_at+i,byte,88) for i,byte in enumerate(b'XFORMER') if byte!=88]
        assert observed_changes==expected_changes
    for extent in [11,512,513]:
        extent_case(extent)
    print('PASS original cleanup qualifier, fallback failure and actual small-pool mutation',flush=True)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sdk',type=Path)
    parser.add_argument('--lower',type=Path)
    parser.add_argument('--cli',type=Path)
    parser.add_argument('--rebind-to',type=Path)
    parser.add_argument('--bash',type=Path,default=Path('/nix/store/czx7cscpnqqmc9nwmbpnv2zcvck64mmf-bash-5.3p20/bin/bash'))
    parser.add_argument('--inside',action='store_true',help=argparse.SUPPRESS)
    args=parser.parse_args()
    if args.inside:
        with tempfile.TemporaryDirectory(prefix='ordinary-cleanup-') as tmp:
            build_and_check(Path(tmp), [Path(p).resolve() for p in os.environ['LEAN_PATH'].split(os.pathsep)], args.bash)
    else:
        flags=[]
        if args.lower:
            flags.extend(['--lower',args.lower.resolve()])
        if args.rebind_to:
            flags.extend(['--rebind-to',args.rebind_to.resolve()])
        if args.cli:
            flags.extend(['--cli',args.cli.resolve()])
        run(sys.executable,'-B',here.parent/'replay.py',args.sdk.resolve(),'--bash',args.bash.resolve(),*flags,
            '--with-prefix',sys.executable,'-B',Path(__file__).resolve(),args.sdk.resolve(),'--inside','--bash',args.bash.resolve())
if __name__ == '__main__':
    main()
