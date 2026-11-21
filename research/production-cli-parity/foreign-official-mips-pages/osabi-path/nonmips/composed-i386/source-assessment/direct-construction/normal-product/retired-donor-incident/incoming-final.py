#!/usr/bin/env python3
"""Read-only incoming-link gate. Named lease releases alone do not authorize removal."""
import argparse,json,os
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('target',type=Path);p.add_argument('--scan-root',action='append',type=Path,required=True);a=p.parse_args();target=Path(os.path.abspath(a.target));hits=[];broken=[];fail=[];count=0
for root in a.scan_root:
 if not root.exists():continue
 for base,dirs,files in os.walk(root,followlinks=False,onerror=lambda e:fail.append(str(e))):
  dirs[:]=[name for name in dirs if "quarantine" not in name.lower()]
  for name in dirs+files:
   q=Path(base)/name
   if not q.is_symlink():continue
   count+=1;raw=q.readlink();lex=Path(os.path.abspath(raw if raw.is_absolute() else q.parent/raw))
   try:effective=q.resolve(strict=False)
   except (OSError,RuntimeError) as e:fail.append(str(q)+': '+str(e));continue
   row={'link':str(q),'lexicalTarget':str(lex),'effectiveTarget':str(effective)}
   if lex==target or lex.is_relative_to(target) or effective==target or effective.is_relative_to(target):hits.append(row)
   if not q.exists():broken.append(row)
print(json.dumps({'target':str(target),'scannedLinks':count,'incoming':hits,'broken':broken,'scanErrors':fail,'removalEligible':not hits and not fail,'rule':'Also require all explicit leases released and ownership classification; this script never deletes.'},indent=2))
raise SystemExit(bool(hits or fail))
