#!/usr/bin/env python3
"""No compiler. Auto-cleaned existing-package loader discriminator."""
import argparse,tempfile,subprocess,pathlib,gzip,tarfile,shutil,json,hashlib
p=argparse.ArgumentParser();p.add_argument('--repo',type=pathlib.Path,required=True);p.add_argument('--kit',type=pathlib.Path);a=p.parse_args();here=pathlib.Path(__file__).resolve().parent
with tempfile.TemporaryDirectory(prefix='mips-name-semantics-') as td:
 w=pathlib.Path(td)
 if a.kit:(w/'kit').symlink_to(a.kit.resolve(),target_is_directory=True)
 else:
  recover=pathlib.Path.home()/'.cache/patchelf-research/retired-experiments/suite-native-parents-20261120/recover.py'
  subprocess.run(['python3',str(recover),str(w/'kit'),'usr/bin/qemu-mipsel-static','cross-mips/prefix/usr/mipsel-linux-gnu/lib/ld.so.1','cross-mips/prefix/usr/mipsel-linux-gnu/lib/libc.so.6'],check=True)
 for n in ['source','libfoo','libbar']:
  path='research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/'+n+'.gz'
  blob=subprocess.check_output(['git','-C',str(a.repo),'show','471decca:'+path]);(w/(n+'.elf')).write_bytes(gzip.decompress(blob))
 with tarfile.open(here/'providers.tar.gz') as t:t.extractall(w,filter='data')
 shutil.copyfile(here/'check.py',w/'check.py');subprocess.run(['python3',str(w/'check.py')],check=True)
 got=json.loads((w/'results.json').read_text());expected=json.loads((here/'results.json').read_text());assert got==expected,(got,expected)
 print('PASS: all nine loader cases and exact source/provider/kit/result records match')
