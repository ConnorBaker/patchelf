"""Check source line counts, named module reach and the archived native IR comparison."""
import gzip,hashlib,json,pathlib,subprocess,sys
repo=sys.argv[1];root=pathlib.Path(__file__).resolve().parent
def git(*args):return subprocess.check_output(['git','-C',repo,*args])
def read(ref,path):return json.loads(gzip.decompress(git('show',ref+':'+path)))
base='research/production-cli-parity/cli-completeness-5df/effective-nodeflib-laws/shared-command/joined-ecbf89d1/'
main=read('564c2267f','research/production-cli-parity/provider-name-retention/provider-only/parent.gz')
lib=json.load(gzip.open(root/'bindings.json.gz'))
summary=json.loads((root/'summary.json').read_text())
native=read('941c6ec6f','research/production-cli-parity/provider-name-retention/original-group/native-ecbf89d1/bindings.json.gz')
for name in lib:
 key='.lake/build/lib/lean/'+name.replace('.','/')+'.ir'
 if name!='Patchelf':assert lib[name]['facets']['.ir']==native['artifacts'][key]
changed=set(summary['changed'])
for roster in [main,read('b1cf73dc6',base+'public/bindings.json.gz'),read('b1cf73dc6',base+'cache/bindings.json.gz')]:assert not changed.intersection(roster)
for rev,scopes in summary['scopes'].items():
 paths=git('ls-tree','-r','--name-only',rev,'lean').decode().splitlines()
 def counts(b):return (len(b.splitlines()),sum(bool(l.strip()) for l in b.splitlines()))
 source={p:counts(git('show',rev+':'+p)) for p in paths if p.endswith('.lean')}
 def measure(rows):
  lines=[source['lean/'+n.replace('.','/')+'.lean'] if not n.startswith('Cli.') else (main[n]['physical'],main[n]['nonblank']) for n in rows]
  return [len(lines),*map(sum,zip(*lines))]
 assert scopes==dict(main=measure(main),library=measure(lib),union=measure(set(main)|set(lib)),allTrackedLean=[len(source),*map(sum,zip(*source.values()))])
 print(rev,scopes)
