"""Restore the fourteen hashed split inputs and two package providers for the native replay."""
import gzip,hashlib,json,subprocess,sys
from pathlib import Path
here=Path(__file__).resolve().parent;stage,repo=map(Path,sys.argv[1:]);p=stage/'split';p.mkdir()
base=gzip.decompress((here/'split-export/base.elf.gz').read_bytes())
for name,v in json.loads((here/'split-export/source-bytes.json').read_bytes()).items():
 b=bytearray(base)
 for pos,n in v['bytes']:b[pos]=n
 assert hashlib.sha256(b).hexdigest()==v['sha256'];(p/name).write_bytes(b)
(p/'candidate-results.json').write_bytes((here/'candidate-results.json').read_bytes());(p/'tail-request').write_bytes(b'$ORIGIN/libs\0Z')
libs=p/'libs';libs.mkdir()
for n in ['libfoo','libbar']:
 source=f'471decca:research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/{n}.gz'
 (libs/(n+'.so')).write_bytes(gzip.decompress(subprocess.check_output(['git','-C',repo,'show',source])))
