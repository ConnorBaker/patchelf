#!/usr/bin/env python3
import argparse,gzip,hashlib,json
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--product',type=Path,required=True);p.add_argument('--sdk',type=Path,required=True);a=p.parse_args();D=Path(__file__).resolve().parent
H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();R=lambda n:Path(*n.split('.'))
x=json.loads(gzip.decompress((D/'product-bindings.json.gz').read_bytes()));r=json.loads((D/'receipt.json').read_text());assert H(a.sdk/'bin/lean')==r['sdkLeanSha']
for name,sha in x['sourceInputs'].items():assert H(a.product/name)==sha,name
bindings=0
for name,m in x['modules'].items():
 for ext,sha in m['facets'].items():
  home=a.product/('.lake/build/ir' if ext.startswith('.c') else '.lake/build/lib/lean');assert H(Path(str(home/R(name))+ext))==sha,(name,ext)
 for dep,filename,sha in m['compilerImports']:
  home=a.product/('.lake/packages/Cli/.lake/build/lib/lean' if dep.startswith('Cli.') else '.lake/build/lib/lean');assert H(home/R(dep).parent/filename)==sha,(name,dep,filename);bindings+=1
assert bindings==r['compilerImportFacetBindings'];print(json.dumps({'status':'PASS','setups':len(x['modules']),'bindings':bindings,'fresh':len(x['fresh']),'scope':'recorded proof-product source/facets/import context; no native/public rebind'},sort_keys=True))
