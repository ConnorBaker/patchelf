"""Materialize hash-checked inherited proof sources for the two registered file theorems."""
import argparse
from pathlib import Path
import runpy
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
CACHE = HERE.parents[2]
UNION = runpy.run_path(str(CACHE / 'shared-object-reader/uncached-publication/replay.py'))
SELECT = UNION['PARENT']['BASE']
BASE = SELECT['base']
G = UNION['G']
GRAPH = UNION['BASE'] | UNION['delta'](UNION['HERE'] / 'bindings-delta.json.gz')
GRAPH.update(UNION['delta'](UNION['HERE'] / 'repaired-delta.json.gz'))


def materialize(out):
    ordered = out / 'ordered'
    (out / 'Patchelf/Elf').mkdir(parents=True)
    BASE['sources'](out, out)
    for module in SELECT['LAWS']:
        shutil.copyfile(CACHE / 'selective-roster' / (module + '.lean'), out / (module + '.lean'))
    for patch in ('concision/proof.patch', 'selective-roster/proof.patch', 'shared-object-reader/proof.patch'):
        subprocess.run(['patch', '-s', '-p1', '-i', CACHE / patch], cwd=out, check=True)
    UNION['ORDERED']['sources'](ordered)
    shutil.copyfile(ordered / 'SourceFile.lean', out / 'SourceFile.lean')
    shutil.copyfile(CACHE.parent / 'source-proof/ReplacementRun.lean', out / 'ReplacementRun.lean')
    subprocess.run(['patch', '-s', '-p1', '-i', UNION['HERE'] / 'source.patch'], cwd=out, check=True)
    for n in G['cone'](GRAPH, ('SourceFile', 'CachePublication')) - BASE['PRODUCT'].keys():
        src = out / G['path'](n)
        assert G['digest'](src) == GRAPH[n]['source'], n
    return out


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    materialize(parser.parse_args().directory.resolve())
