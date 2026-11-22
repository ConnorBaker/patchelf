from pathlib import Path
import runpy
import struct
import tarfile

HERE=Path(__file__).resolve().parent
def fixtures(d):
    with tarfile.open(HERE.parents[1]/'normal-native-8d616f014/three-fixtures.tar.gz') as archive:
        src=archive.extractfile('source').read();(d/'libpkgdep.so').write_bytes(archive.extractfile('libpkgdep.so').read())
    build=runpy.run_path(str(HERE.parent/'split_rows.py'))['build']
    for cut in [192,200,208]:
        for flag in [0,2,6]:
            b=build(src,cut)
            struct.pack_into('<I',b,64+4*56+4,flag)
            (d/f'cut{cut}-{flag}').write_bytes(b)
