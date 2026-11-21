"""Reconstruct the historical proof without changing any of its original-source checks."""
import os,subprocess,sys
from pathlib import Path
def main():
 repo,sdk,w,lower=map(Path,sys.argv[1:5]); method=sys.argv[5]; here=repo/'research/lean-api-audits/ordered-edit-observation/retag/validity';w.mkdir(parents=True,exist_ok=True)
 script=(here/'replay.py').read_text();lo=script.index("  run([here.parent/'build.sh'");hi=script.index("  imports={}",lo)
 import textwrap
 env=dict(os.environ,SDK=str(sdk.parent),PATH=str(sdk)+os.pathsep+os.environ['PATH'],LEAN_PATH=str(w)+os.pathsep+str(lower)+os.pathsep+os.environ.get("EXTRA_LEAN_PATH",""))
 def run(args):subprocess.run(args,env=env,cwd=w,check=True)
 def blob(c,p):return subprocess.check_output(['git','-C',repo,'show',c+':'+p],text=True)
 def changed(n,s):
  f=w/n;f.write_text(s);return subprocess.check_output(['patch','--silent','-o','-','-i',here/(n+'.patch'),f],text=True)
 ctx=dict(here=here,repo=repo,sdk=sdk,w=w,lower=lower,run=run,blob=blob,changed=changed,retag='63d4bc04c77dbd740b425044ab1554aad0472910',product='912e9c71f720acba80fd6ded84fa51b76ca7d18b')
 exec(textwrap.dedent(script[lo:hi]),ctx)
 for n in ("Retag","Fresh"):(w/(n+".lean")).write_bytes((here.parent/(n+".lean")).read_bytes())
 if method=='new':
  subprocess.run(['patch','--silent','-p1','-i',Path(__file__).resolve().parent/'source.patch'],cwd=w,check=True)
 for n in ['Core','ShapeUpdate','RoundtripSupport','DecodedFrame','Transport','Wire','Joined']:
  run([sdk/'lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean'])
 run([sdk/'leanchecker','Joined'])
if __name__=='__main__':main()
