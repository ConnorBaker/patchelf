#!/usr/bin/env python3
import argparse,hashlib,json,pathlib,subprocess,os
p=argparse.ArgumentParser();p.add_argument('--entry',required=True,type=pathlib.Path);p.add_argument('--frame',required=True,type=pathlib.Path);p.add_argument('--reference',required=True);p.add_argument('--out',required=True,type=pathlib.Path);a=p.parse_args()
assert a.entry.is_symlink();a.out.mkdir(exist_ok=False)
r=subprocess.run([str(a.frame.resolve()),str(a.entry),str(a.out/'symlink.nar'),'31',a.reference],capture_output=True,text=True,check=True)
found={line.split()[0] for line in r.stdout.splitlines()};assert found=={'raw'},r.stdout
report={'entry':str(a.entry),'target':os.readlink(a.entry),'followed_sha256':hashlib.sha256(a.entry.read_bytes()).hexdigest(),'reference':a.reference,'stdout':r.stdout,'nar_sha256':hashlib.sha256((a.out/'symlink.nar').read_bytes()).hexdigest(),'nar_bytes':(a.out/'symlink.nar').stat().st_size}
(a.out/'counter.json').write_text(json.dumps(report,indent=2)+'\n');print('PASS: symlink NAR differs from followed raw ELF')
