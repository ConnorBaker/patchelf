"""Compare registered replacements with independent readers of either NEEDED occurrence."""
import argparse
import json
import os
from pathlib import Path
import runpy
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
GRID = runpy.run_path(str(HERE.parent / 'overlap.py'))
FIXTURE = GRID['PARENT']
RUN = HERE.parents[3] / 'FileRun.lean'
ROOT = Path(subprocess.check_output(['git', '-C', HERE, 'rev-parse', '--show-toplevel'], text=True).strip())


def run(lean, baseline, group, evidence, check_proof, registered=None):
    with tempfile.TemporaryDirectory(prefix='patchelf-occurrence-group-') as tmp:
        work = Path(tmp)
        FIXTURE['fixtures'](ROOT, work)
        original = (work / 'strict').read_bytes()
        _, sections, labels = FIXTURE['CACHE']['sections'](original)
        dyn = sections[labels.index(b'.dynamic')]
        pool = sections[dyn[6]]
        sym = sections[labels.index(b'.symtab')]
        word = dyn[4] + 26 * 16 + 8
        assert struct.unpack_from('<QQ', original, word-8) == (0x6ffffff9, 4)
        cases = [
              (False, 0, False), (False, 200, False), (False, 211, False),
              (False, 213, False), (True, 200, False),
              (True, 200, True), (True, 456, False), (True, 469, False)]
        for two_names, path, second_watch, repeated in [(*row, False) for row in cases] + [(True,200,False,True)]:
            src = bytearray(original)
            struct.pack_into('<QQ',src,word-8,1,200)
            struct.pack_into('<Q',src,GRID['RUNPATH'],path)
            ids = ['25:47', '25:50']
            if second_watch:
                # Subscribe a third symbol to byte 1 of the second index.
                # On the source it reads zero. Code 456 would require one.
                a,b = (sym[4] + j*sym[9] for j in (50,79))
                src[b+4:b+24] = src[a+4:a+24]
                struct.pack_into('<Q',src,b+8,dyn[3]+word+1-dyn[4])
                ids.append('25:79')
            dest_index = 456 if two_names else 200
            expected = bytearray(src)
            at = pool[4]+dest_index
            expected[at:at+14] = b'libother.so:x\0'
            for off in (word, GRID['NEEDED']):
                struct.pack_into('<Q',expected,off,dest_index)
            source, dest = work/'source', work/'result'
            source.write_bytes(src)
            FIXTURE['loader'](source)
            options = GRID['REPLACEMENTS'] if two_names else GRID['REPLACEMENTS'][3:]
            if repeated:
                options = ['--replace-needed','libother.so','discarded.so',*options]
            assert options[-3:] == ['--replace-needed','libother.so','libother.so:x']
            literal = [*options,'--output',dest,source]
            tag = {'two_names':two_names,'runpath':path,'third_subscriber':second_watch,
                   'repeated_key':repeated,'source':FIXTURE['digest'](src),'proposal':FIXTURE['digest'](expected)}
            allowed = not second_watch and (path not in range(dest_index,dest_index+13))
            runners = [('one',[lean,'--run',RUN],dict(os.environ, LEAN_PATH=str(baseline))),
                       ('group',[lean,'--run',RUN],dict(os.environ, LEAN_PATH=str(group)))]
            if registered is not None:
                runners.append(('registered',[registered],os.environ))
            for name,command,env in runners:
                dest.write_bytes(b'sentinel')
                prior = dest.stat()
                args = [*command,*ids,'--',*literal]
                cli = subprocess.run(args,env=env,capture_output=True,text=True)
                assert source.read_bytes()==src and not cli.stdout
                ok = name != 'one' and allowed
                if ok:
                    assert cli.returncode == 0 and not cli.stderr and dest.read_bytes()==expected, (tag,name,cli)
                    FIXTURE['loader'](dest)
                else:
                    assert cli.returncode==1 and cli.stderr and dest.read_bytes()==b'sentinel' and dest.stat().st_mtime_ns==prior.st_mtime_ns, (tag,name,cli)
                if name == 'group':
                    grouped_streams = (cli.returncode,cli.stdout,cli.stderr)
                if name == 'registered':
                    assert (cli.returncode,cli.stdout,cli.stderr) == grouped_streams, (tag,cli)
                tag[name] = [cli.returncode,cli.stderr.strip()]
            if check_proof:
                conf=subprocess.check_output([lean,'-DwarningAsError=true','--run',HERE/'SourceCase.lean',
                    'yes' if second_watch else 'no',*literal],
                    env=dict(os.environ, LEAN_PATH=str(group)),text=True).strip()
                assert (conf=='certified' if allowed else conf.startswith('refused ')),(tag,conf)
                tag['original_certificate']=conf
            print(json.dumps(tag, separators=(',',':')),file=evidence,flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lean',type=Path)
    parser.add_argument('baseline',type=Path)
    parser.add_argument('group',type=Path)
    parser.add_argument('--check-proof',action='store_true')
    parser.add_argument('--registered',type=Path,help='compiled FileRun entry linked to the grouped product')
    args=parser.parse_args()
    import sys
    run(args.lean,args.baseline,args.group,sys.stdout,args.check_proof,args.registered)
