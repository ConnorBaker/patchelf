"""Prepare the 599 singleton original-hole controls from the installed zstd shared object."""
import argparse, json, runpy, struct
from pathlib import Path

HERE = Path(__file__).resolve().parent
winner = runpy.run_path(str(HERE.parent/'replay.py'))
geom = runpy.run_path(str(winner['parent']['publication']/'replay.py'))

def generate(d,installed):
    for limit in [40,43]:
        src = geom['with_os'](geom['zero_comment'](installed.read_bytes()),limit,1)
        (d/str(limit)).write_bytes(src)
        assert winner['digest'](d/str(limit))==json.loads((HERE.parent/'results.json').read_text())['cases'][str(limit)]['source']
        for label,pos,value in [('mark',983144,171),('mid',1048719,171),('end',1101855,193)]:
            marked = bytearray(src)
            assert marked[pos]==0
            marked[pos]=value
            (d/f'{limit}-{label}').write_bytes(marked)
            row,=struct.unpack_from('<Q',marked,40)
            assert struct.unpack_from('<IIQQQQIIQQ',marked,row)==(0,)*10
            struct.pack_into('<QQ',marked,row+24,pos,1)
            name=f'{limit}-null' if label=='mark' else f'{limit}-null-{label}'
            (d/name).write_bytes(marked)
if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__);cli.add_argument('directory',type=Path)
    cli.add_argument('--installed',type=Path,default=Path.home()/'.mamba/envs/handheld/lib/libzstd.so.1.5.7')
    a=cli.parse_args();generate(a.directory,a.installed)
