"""Invoke the unchanged proof-bearing CheckOutput in the supplied fresh 47 graph."""
from pathlib import Path
import hashlib,json,os,subprocess,sys
repo,lean,overlay,canonical,permuted,emitted=map(Path,sys.argv[1:7]); current_imports=sys.argv[7]
client=repo/'research/production-cli-parity/path-version-needs/fitting-source-choice/mode-source/checked/independent/CheckOutput.lean'
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
r=dict(client=digest(client),modeOutcome=digest(overlay/'ModeOutcome.olean'),results=[])
for src,stem in [(canonical,'source'),(permuted,'split-order-source')]:
    targets=[emitted/f'{stem}-{mode}.so' for mode in ['run','force']]
    env=dict(os.environ,LEAN_PATH=str(overlay)+os.pathsep+current_imports)
    out=subprocess.check_output([lean,'-DwarningAsError=true','--run',client,src,*targets],env=env,text=True).splitlines()
    assert out==['force=false exact=196977','force=true exact=196977']
    r['results'].append(dict(source=digest(src),targets=[digest(f) for f in targets],checks=out))
print(json.dumps(r,indent=2))
