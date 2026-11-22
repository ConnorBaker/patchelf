"""Reconstruct, re-elaborate and kernel check the public FORCE source contracts."""
import argparse
import gzip
import json
from pathlib import Path
import runpy
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
PARENT=HERE.parents[1]
before=runpy.run_path(str(PARENT/'replay.py'))
utils=before['generic']
read=before['read']
source='75e2eee5691fabf1489d7eff1a3720f510f21cdc'
ledgerSHA='f3f357c32d63f691ad8f8ed0b624212448495f36bae6d366d8512f7fbd1cb985'
roots={'actual':['ChoiceValidity','ClassPublic','NoClassEffect','SeparateValidity','PublicValidation','Forced'],
       'covered':['ChoiceValidity','OriginalCover','CoverCase']}

def restore(work,stage,view,graph,normal,donor):
    previous=read(PARENT/'graphs.json.gz')[view]
    recipes=read(HERE/'source-deltas.json.gz')
    before['restore'](work,stage,{n:r for n,r in previous.items() if n not in normal},donor)
    for n,r in graph.items():
        rel=utils['source_path'](n);dst=stage/rel;dst.parent.mkdir(parents=True,exist_ok=True)
        if n in normal:
            for ext,h in {'.lean':r['sourceSHA'],**r['facets']}.items():
                f=(donor/rel).with_suffix(ext);assert utils['sha'](f)==h,(n,ext)
                utils['copy'](f,dst.with_suffix(ext))
        elif fix:=recipes.get(r['sourceSHA']):
            if 'source' in fix:dst.write_bytes((HERE/fix['source']).read_bytes())
            else:
                assert utils['sha'](dst)==fix['previous'],n
                subprocess.run(['patch','--quiet',dst],input=fix['diff'],text=True,check=True)
        assert utils['sha'](dst)==r['sourceSHA'],n
    (work/'version').write_bytes(before['at'](source,'version'))

def make_note(src):
    """Use the 12-byte alignment gap following .fini and the former EH_FRAME program record."""
    b=bytearray(src);ph=struct.unpack_from('<Q',b,32)[0];slot=ph+3*56;pos=896836
    assert struct.unpack_from('<I',b,slot)[0]==0x6474e550 and b[pos:pos+12]==bytes(12)
    struct.pack_into('<III',b,pos,0,0,0x425354)
    struct.pack_into('<II6Q',b,slot,4,4,pos,pos,pos,12,12,4)
    return b

def cases(work,stage,sdk,view,inputs):
    controls=json.loads((HERE/'controls.json').read_text())
    call=lambda name,*argv:utils['invoke'](stage,sdk,sdk/'lean',*utils['FLAGS'],'--run',name,*argv).strip()
    if view=='actual':
        for key,expected in controls['original'].items():
            inp=inputs/key;dest=work/(key+'.out');assert utils['sha'](inp)==expected['source']
            assert call(stage/'OriginalCase.lean',inp,'Z' if key=='529' else '$ORIGIN/../lib',dest)==expected['stdout']
            assert ({'issued':utils['sha'](dest)} if dest.exists() else {})==expected['files']
        note=work/'40-note';note.write_bytes(make_note((inputs/'40').read_bytes()))
        assert utils['sha'](note)==controls['note']['source']
        assert call(HERE/'NoteChallenge.lean',note)==controls['note']['challenge']
        for script,expected in [(stage/'OriginalCase.lean','qualified'),(HERE/'IssueNote.lean','issued')]:
            dest=work/expected
            arbitrary=[note,'$ORIGIN/../lib',dest] if expected=='qualified' else [note,dest]
            assert call(script,*arbitrary)==controls['note'][expected]
            assert utils['sha'](dest)==controls['note']['output']
    else:
        for off,mode in [(1048719,'accepted'),(983144,'source')]:
            name=f'43-{off}';expected=controls['covered'][name];file=work/name;dest=work/(name+'.out')
            b=bytearray((inputs/'43').read_bytes());assert b[off]==0;b[off]=171;file.write_bytes(b)
            assert utils['sha'](file)==expected['source']
            assert call(stage/'CoverCase.lean',file,dest,mode)==expected['stdout']
            assert ({'issued':utils['sha'](dest)} if dest.exists() else {})==expected['files']

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('sdk',type=Path);p.add_argument('product',type=Path,help='flat normal source/facet prefix')
    p.add_argument('ledger',type=Path,help='75e normal AOT ledger')
    p.add_argument('--view',choices=roots,default='actual')
    p.add_argument('--no-notes',action='store_true',help='reconstruct the narrower retired proof')
    p.add_argument('--inputs',type=Path,help='actual original 40/43/96/529; replay human-facing controls')
    args=p.parse_args();sdk=args.sdk.resolve();donor=args.product.resolve()
    assert utils['sha'](args.ledger)==ledgerSHA
    normal=read(args.ledger);assert utils['sha'](sdk/'lean')==normal['sdk']['lean']
    graph=read(HERE/('no-notes-bindings.json.gz' if args.no_notes else 'bindings.json.gz'))[args.view]
    with tempfile.TemporaryDirectory(prefix='patchelf-source-winner-') as tmp:
        work=Path(tmp);stage=work/args.view;stage.mkdir()
        restore(work,stage,args.view,graph,normal['modules'],donor)
        utils['build'](stage,sdk,graph,normal['modules'],work)
        utils['invoke'](stage,sdk,sdk/'leanchecker',*roots[args.view])
        if args.inputs:
            assert not args.no_notes
            cases(work,stage,sdk,args.view,args.inputs.resolve())
        print(f'{args.view}, {len(graph)} source/facet-verified modules and {len(roots[args.view])} kernel roots')
if __name__=='__main__':main()
