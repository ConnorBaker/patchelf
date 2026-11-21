"""Rebuild the 22 originals/operands, run one editor, compare every exit and full output."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess
import tempfile
import runpy
import os

HERE = Path(__file__).resolve().parent
BASE = 'research/production-cli-parity/upstream-skips/selected-ea8d81e4a/elf32-add-needed/ordered-add/reissue/ordered-cursor/genuine-cache'
MIPS = 'research/production-cli-parity/option-reachability-67896975/current-ff2-ad5f/dedicated-invalidation/reader-source/ordinary-cache-source-c326/fixtures.json.gz'

def fromgit(repository, rev, path):
    return gzip.decompress(subprocess.check_output(['git','-C',repository,'show',rev+':'+path]))

def prepare(repository):
    original = fromgit(repository,'6747873be81884f0ab7b95a43d7a33706e529ce4',BASE+'/cached-output.elf.gz')
    assert hashlib.sha256(original).hexdigest()=='f48fc746a718e132fadbd5f7ae61e1a52f065a9c4957d7bec825cf44aef7a6c8'
    Path('cached').write_bytes(original)
    sh = struct.unpack_from('<I',original,32)[0]
    marked = bytearray(original)
    struct.pack_into('<I',marked,sh+40+24,24)
    Path('marked').write_bytes(marked)
    alias = bytearray(original)
    alias[sh+40:sh+80] = original[sh+24*40:sh+25*40]
    Path('alias').write_bytes(alias)
    blank = bytearray(original)
    for off,width in [(468,4),(11004,4),(11008,4),(12288,80)]:
        blank[off:off+width] = bytes(width)
    Path('nocache').write_bytes(blank)
    for name,row in json.loads(fromgit(repository,'200d089c4a6f3ad881f596f46809282bac086af3',MIPS)).items():
        Path(name).write_bytes(bytes.fromhex(row['bytes']))
    runpy.run_path(str(HERE/'counted.py'))

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('repository',type=Path)
    parser.add_argument('editor',type=Path)
    args=parser.parse_args()
    repo,editor=args.repository.resolve(),args.editor.resolve()
    expected=json.loads((HERE/'bytes.json').read_text())['latest']
    with tempfile.TemporaryDirectory() as tmp:
        os.chdir(tmp)
        prepare(repo)
        checked=0
        for filename in ['Matrix','Counted','Mips']:
            for src,argv,label in re.findall(r'^  runCached "([^"]+)" (\[.*?\]) "([^"]+)"$',(HERE/(filename+'.lean')).read_text(),re.M):
                dst=Path('out')
                dst.write_bytes(b'sentinel')
                proc=subprocess.run([editor,*json.loads(argv),'--output',dst,src],capture_output=True)
                data=dst.read_bytes()
                row=expected[label]
                assert proc.returncode==int(row['size']==8), (label,proc.returncode,proc.stderr)
                assert len(data)==row['size'] and hashlib.sha256(data).hexdigest()==row['sha256'], label
                checked+=1
        assert checked==22
        print(f'{checked} complete command outcomes matched')
if __name__=='__main__':
    main()
