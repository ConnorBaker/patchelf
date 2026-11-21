"""Replay the prior public command populations against a rebuilt joined compiler tier."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import sys,subprocess,os,gzip,json,hashlib
repo,j,sdk=map(lambda a:Path(a).resolve(),sys.argv[1:4])
g=lambda r,p:subprocess.check_output(['git','-C',repo,'show',r+':'+p])
p=j/'public';c=j/'cache';q='research/production-cli-parity/option-reachability-67896975/current-ff2-ad5f/dedicated-invalidation/reader-source/ordinary-cache-source-c326'
s='research/production-cli-parity/grow-eof-dispatch/section-readings/program-readings/joined-0834265e/common-command/on-c92c8d14'
def ck(k):
 r=subprocess.run([sys.executable,p/'previous/controls.py',repo,p,sdk,k],capture_output=True);(j/(k+'.focus.log')).write_bytes(r.stdout+r.stderr);r.check_returncode()
with ThreadPoolExecutor(max_workers=4)as pool:
 jobs=[pool.submit(ck,k)for k in ['mips','bare','i386']]
 for f in jobs:f.result()
for k,old in [('PublicWidthCases','width-expected.log'),('CrossedCases','cross-expected.log')]:
 assert (p/'logs'/(k+'.log')).read_bytes()==(p/'previous'/old).read_bytes(),k

print('PUBLIC original mips/bare/i386 populations and width/cross cases PASS')
