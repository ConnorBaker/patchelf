#!/usr/bin/env python3
"""Rebuild the actual adapters over an explicitly supplied coherent covered-role prefix."""
import argparse,pathlib,os,subprocess,tempfile
p=argparse.ArgumentParser();p.add_argument('--sdk',type=pathlib.Path,required=True);p.add_argument('--imports',required=True);a=p.parse_args()
here=pathlib.Path(__file__).resolve().parent
with tempfile.TemporaryDirectory(prefix='allfacts-wp-') as tmp:
 env=os.environ.copy();env['LEAN_PATH']=tmp+':'+a.imports
 for name in ['Baseline','Direct','Probe','DirectAdapters','WPAdapters','Controls']:
  subprocess.run([str(a.sdk/'bin/lean'),'-o',str(pathlib.Path(tmp)/(name+'.olean')),name+'.lean'],cwd=here,env=env,check=True)
