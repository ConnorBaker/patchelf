from pathlib import Path
import sys,subprocess,json,gzip,os,hashlib,tarfile
d=Path(sys.argv[1]);w=d/'lib';w.mkdir(exist_ok=True);s=lambda x:hashlib.sha256(x).hexdigest()
a=json.load(gzip.open(d/'old.gz'));b=json.load(gzip.open(d/'bare.gz'));reg=json.load(gzip.open(d/'sources.gz'))['sources']
P='research/production-cli-parity/foreign-official-mips-pages/osabi-path/source-public/f664-mips';Q='research/production-cli-parity/grow-eof-dispatch/section-readings/program-readings/joined-0834265e/common-command'
def git(refpath):return subprocess.check_output(['git','show',refpath])
peer=json.loads(gzip.decompress(git('60987fd70:research/production-cli-parity/dual-path-provider/role-action/optional/selected.json.gz')))
with tarfile.open(d/'overrides.tar.gz') as ar:over={Path(t.name).stem:ar.extractfile(t).read() for t in ar.getmembers()}
for k in a.keys() & b.keys():
 if k not in peer:assert a[k]['source']==b[k]['source'],k
for k in (set(a)|set(b))-set(peer):
 if k not in a: blob=git('e0dd91530:'+P+'/final-0834265e/standalone-set/source/'+k+'.lean')
 elif k in ['ModeLiteralRun','GroupMain','LiteralArgs','PackageCommands']:blob=git('3747dc943:'+Q+'/source/'+k+'.lean')
 elif k in ['ModeFile','ModePublication']:blob=git('767ddd454:'+P+'/final-0834265e/source/'+k+'.lean')
 elif k in over:blob=over[k]
 else:blob=subprocess.check_output(['git','cat-file','blob',reg[k]['blob']])
 assert s(blob)==(a.get(k) or b[k])['source'],k
 (w/(k+'.lean')).write_bytes(blob)
print('sources',len(list(w.glob('*.lean'))))
