"""Reopen the counted operand at every source-selected MIPS string index."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import tempfile

sha = lambda value: hashlib.sha256(value).hexdigest()
p = argparse.ArgumentParser()
p.add_argument('repo', type=Path)
p.add_argument('candidate_zst', type=Path)
p.add_argument('reference', type=Path)
args = p.parse_args()
family = Path('research/production-cli-parity/foreign-official-mips-pages')
index = family/'residual-consumers/backing-insertion/source-geometry/field-image/public-realization/joined-meaning/dynamic-name-owners/native-aecca572/indexed.py'
image = runpy.run_path(str(args.repo/index))['image']

def read_file(data, window):
    observations = {}
    for label, view in image(data).items():
        path, = [row for row in view['rows'] if row[1] in (15, 29)]
        row_file, tag, index, decoded = path
        offset = view['poolFile'] + index
        assert index + window <= view['size']
        live = []
        for row, kind, name_index, name in view['rows']:
            if kind in (15, 29):
                continue
            start = view['poolFile'] + name_index
            stop = start + len(bytes.fromhex(name)) + 1
            live.append([row, kind, name_index, start, stop, name])
        observations[label] = dict(row=row_file, tag=tag, index=index, pool=view['poolFile'],
                                   file=offset, visible=decoded, bytes=data[offset:offset+window].hex(), nonpath=live)
    assert len(observations) == 11
    return observations

fixture = 'c72091d75:'+str(family/'mode-only/native-799efe3a/fixtures/free.elf.gz')
source = gzip.decompress(subprocess.check_output(['git','-C',args.repo,'cat-file','blob','375acd60171c51af797e6f93e9553d8eded11d87']))
assert sha(source) == '763ef130b7408293dd96622479b4fac534c540668dc34c59627f027b0de9b2ea'
text = b'/nonexistent'
original = read_file(source,len(text)+1)
for r in original.values():
    assert r['bytes'] == (text+b'\0').hex()
    assert all(stop <= r['file'] or start >= r['file']+len(text)+1 for _,_,_,start,stop,_ in r['nonpath'])
assert sha(args.reference.read_bytes()) == '48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
result = dict(fixture=fixture, source=sha(source), indexedReader=sha((args.repo/index).read_bytes()), inputOSABI=source[7], original=original, outputs={})
with tempfile.TemporaryDirectory() as tmp:
    t=Path(tmp)
    editor=t/'lean'
    with editor.open('wb') as exe:
        subprocess.run(['zstd','-qdc',args.candidate_zst],stdout=exe,check=True)
    editor.chmod(0o700)
    assert sha(editor.read_bytes()) == 'f4ac77d06915fd0a60fb9b618e94f57544a995559c51a6d99582b13e342fabdd'
    src=t/'original'; src.write_bytes(source)
    for tool,binary in [('3919',editor),('cpp',args.reference.resolve())]:
        for mode,tag in [('rpath',15),('runpath',29)]:
            for suffix in [b'Q',b'R']:
                operand=text+b'\0'+suffix
                arg=t/'operand'; arg.write_bytes(operand)
                dst=t/'out'; dst.write_bytes(b'sentinel')
                opts=['--force-rpath'] if tag==15 else []
                proc=subprocess.run([binary,*opts,'--set-os-abi','linux','--set-rpath','@'+str(arg),'--output',dst,src],capture_output=True)
                data=dst.read_bytes()
                assert (proc.returncode,proc.stdout,proc.stderr,data[7])==(0,b'',b'',3)
                obs=read_file(data,len(operand)+1)
                for label,r in obs.items():
                    assert (r['tag'],r['visible'],r['bytes']) == (tag,text.hex(),(operand+b'\0').hex())
                    assert [(n[1],n[-1]) for n in r['nonpath']]==[(n[1],n[-1]) for n in original[label]['nonpath']]
                locations=sorted({r['file'] for r in obs.values()})
                prior=sorted({r['file'] for r in original.values()})
                result['outputs']['/'.join([tool,mode,suffix.decode()])]=dict(
                    sha=sha(data), status=proc.returncode, stdout='', stderr='', osabi=data[7], reads=obs,
                    locations=locations, previousIntervals={str(k):data[k:k+len(text)+1].hex() for k in prior},
                    totalVisibleOccurrences=data.count(text+b'\0'), operand=operand.hex())
            assert result['outputs'][f'{tool}/{mode}/Q']['sha']!=result['outputs'][f'{tool}/{mode}/R']['sha']
print(json.dumps(result,sort_keys=True,indent=1))
