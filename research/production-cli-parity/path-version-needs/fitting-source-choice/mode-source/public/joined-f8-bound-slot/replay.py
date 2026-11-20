#!/usr/bin/env python3
"""Reuse the checked f8 public parent, rebuilding exactly the bounded-slot reverse."""
from pathlib import Path
import argparse,gzip,json,subprocess,shutil,sys
p=argparse.ArgumentParser();p.add_argument('--parent-packet',type=Path,required=True);p.add_argument('--parent-imports',type=Path,required=True);p.add_argument('--product',type=Path,required=True);p.add_argument('--sdk',type=Path,required=True);p.add_argument('--stage',type=Path,required=True);p.add_argument('--verify-existing',type=Path);a=p.parse_args();q=Path(__file__).resolve().parent;d=a.stage.resolve();packet=d/'packet';packet.mkdir(parents=True,exist_ok=True)
G=json.loads(gzip.decompress((q/'sources.json.gz').read_bytes()));text=json.loads(gzip.decompress((a.parent_packet/'research-sources.json.gz').read_bytes()))
for f in (q/'source').glob('*.lean'):text[f.stem]=f.read_text()
text={n:text[n] for n,r in G.items() if r['category']=='research'};(packet/'research-sources.json.gz').write_bytes(gzip.compress(json.dumps(text).encode(),mtime=0));shutil.copy(q/'sources.json.gz',packet/'sources.json.gz');cost=json.loads((q/'cost.json').read_text());fresh=set(cost['priorF8Public']['sourceReverseFresh']);cost['f8RetainedResearch']=[n for n,r in G.items() if r['category']=='research' and n not in fresh];(packet/'cost.json').write_text(json.dumps(cost));shutil.copy(a.parent_packet/'replay.py',packet/'replay.py');cmd=[sys.executable,str(packet/'replay.py'),'--product',str(a.product),'--pure-imports',str(a.parent_imports),'--sdk',str(a.sdk),'--stage',str(d/'build')]
if a.verify_existing:cmd+=['--verify-existing',str(a.verify_existing)]
subprocess.run(cmd,check=True)
