"""Rebuild the source reverse of the two product edits over the verified 57 unchanged imports."""
import argparse,gzip,hashlib,json,os,shutil,subprocess,tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
for n in ['repo','lower','sdk','qemu','reference','libc','loader']:parser.add_argument('--'+n,required=True,type=Path)
parser.add_argument('--prior',type=Path,help='also rerun 24 compound-option and sentinel controls with the frozen FE6e executable')
args={k:v.resolve() for k,v in vars(parser.parse_args()).items() if v is not None}
if 'prior' in args:assert hashlib.sha256(args['prior'].read_bytes()).hexdigest()=='0d86cfbaaaf65a5c5a159df3e4a45d5fbd324fa39da3290b3736befceab02646' 
def git(route):return subprocess.check_output(['git','-C',args['repo'],'show',route])
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
for n,h in {'reference':'48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261','libc':'31f35ed4544db60e6d236b5a12ae4db9548c2d64be1bbd159ce7bba42b1f01aa','loader':'2475ee4a5f8337f1d64054826f7867725709aaf500a74c171ee5e084b8ce31bc'}.items():assert sha(args[n])==h,n
records=json.loads(gzip.decompress((here/'bindings.json.gz').read_bytes()))
with tempfile.TemporaryDirectory(prefix='i386-extent-') as t:
 d=Path(t);base=d/'lean';base.mkdir()
 for n in ('Patchelf','Cli'):
  for p in (args['lower']/n).rglob('*'):
   if p.is_file():
    o=base/p.relative_to(args['lower']);o.parent.mkdir(parents=True,exist_ok=True);o.symlink_to(p)
 rev='fe6e3bea75ad49e52763fd238a8bb9b1dca33687'
 (d/'version').write_bytes(git(rev+':version'));(d/'src.elf').write_bytes(git('2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386'))
 (d/'MainTrial.lean').write_text('import Patchelf.Main\n')
 for n in ['ClassPlacement','ClassPathSlot']:
  p=base/('Patchelf/Elf/'+n+'.lean');p.unlink();p.write_bytes(git(rev+':lean/Patchelf/Elf/'+n+'.lean'))
  subprocess.run(['patch','-p1','-i',here/(n+'.patch')],cwd=d,check=True)
 for name in ('Rights.lean','Probe.lean','CheckRoom.lean','Sources.lean'):shutil.copy(here/name,d/name)
 shutil.copy(here.parent/'extent-comparison.json',d/'extent.json')
 (d/'guest/lib').mkdir(parents=True);(d/'libs').mkdir()
 shutil.copy2(args['libc'],d/'guest/lib/libc.so.6');shutil.copy2(args['loader'],d/'guest/lib/ld-linux.so.2')
 (d/'libs/libc.so.6').symlink_to('../guest/lib/libc.so.6')
 env=dict(os.environ,**{k.upper():str(v) for k,v in args.items()});env.update(LEAN_PATH=str(base),PATH=str(args['sdk']/'bin')+':'+env['PATH'])
 def call(cmd):return subprocess.check_output(cmd,cwd=d,env=env,text=True)
 print(call(['python3',here/'compile.py']).strip())
 call(['lean','-DwarningAsError=true','-o','Rights.olean','Rights.lean']);env['LEAN_PATH']=f'{base}:{d}'
 call(['leanchecker','Rights']);call(['leanchecker','Patchelf.Main'])
 for m,v in records.items():
  p=(d if m=='Rights' else base)/(m+'.lean')
  assert sha(p)==v['source'] and sha(p.with_suffix('.olean'))==v['olean'],m
  ds=[Path(x) for x in call(['lean','--deps',p]).splitlines()]
  assert {str(x.relative_to(base).with_suffix('')):sha(x) for x in ds if x.is_relative_to(base)}==v['direct'],m
 call(['python3',here/'controls.py']);assert (d/'matrix.json').read_bytes()==(here/'matrix.json').read_bytes()
 assert json.loads(call(['python3',here/'lastbyte.py']))==json.loads((here/'lastbyte.json').read_bytes())
 call(['python3',here/'two_origins.py'])
 assert call(['lean','--run','Sources.lean','separate-owner.elf','unequal-active.elf'])==(here/'sources.log').read_text()
 fixtures='research/production-cli-parity/mips-runtime-debug/active-debug-add/adjacent/fixtures.py'
 (d/'debug-fixtures.py').write_bytes(git('7f1fb4d32:'+fixtures));call(['python3',d/'debug-fixtures.py',args['repo'],d/'mips'])
 assert json.loads(call(['python3',here/'mipscases.py']))==json.loads((here/'mips.json').read_bytes())
 if 'prior' in args:
  assert json.loads(call(['python3',here/'broader.py']))==json.loads((here/'broader.json').read_bytes())
  print('Verified 24 additional FE6e and candidate normal calls including paired interpreter and no-clobber.')
 print('Verified 107 product modules, one separate proof, 34 i386 commands, last-byte ownership, and five paired MIPS controls.')
