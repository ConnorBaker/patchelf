"""Rebuild the original word from the selected GNU fixture and run ordinary command observations."""
import argparse,hashlib,importlib.util,struct,subprocess,sys,tempfile
from pathlib import Path
from width import run
p=argparse.ArgumentParser()
for name in ['repo','editor','validator','report']:p.add_argument(name,type=lambda v:Path(v).resolve())
a=p.parse_args()
with tempfile.TemporaryDirectory(prefix='declared-source-') as root:
 w=Path(root)
 for name in ('grow.py','probe.s','dynamic.ld'):
  (w/name).write_bytes(subprocess.check_output(['git','-C',a.repo,'show','03b09da906d44a3eadba7d2dd90a16b68e1f7c63:lean/tests/fixtures/page-tail/'+name]))
 spec=importlib.util.spec_from_file_location('generator',w/'grow.py');module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
 data,_=module.build(w,'/original/long','libsample.so');assert hashlib.sha256(data).hexdigest()=='0b0cbd82fc88067c8a5f9d53eb74153c625bff280cd46d20e9c779c8170d0ac0'
 word=bytearray(data);symbol=0xf0+24;word[symbol+4]=17;struct.pack_into('<HQQ',word,symbol+6,8,0x400210,8);assert hashlib.sha256(word).hexdigest()=='7d39b950944a0dc4ae745d1e15609b19949a807bfbe52d83c229f313a03e2716'
 (w/'word').write_bytes(word);run(a.editor,a.validator,w/'word',a.report)
