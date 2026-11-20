"""Check original success transport and link renamed definitions to the chosen graph."""
import argparse, hashlib, json, os, subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for k in ['build','donor','sdk','out']:p.add_argument('--'+k,required=True,type=Path)
p.add_argument('--extra-old',type=Path)
a=p.parse_args();here=Path(__file__).resolve().parent/'proof';out=a.out.resolve();out.mkdir(parents=True,exist_ok=True)
pins=json.loads((here.parent/'results/comparison-sources.json').read_text())
for n,record in pins.items():
 assert hashlib.sha256((here/n).read_bytes()).hexdigest()==record['sha256'],n
b=a.build.resolve();w=a.donor.resolve();sdk=a.sdk.resolve()
parent=[b/'old']+([a.extra_old.resolve()] if a.extra_old else [])+[w/'lib']
for variant in ('old','joined'):
 d=out/variant;d.mkdir(exist_ok=True)
 env={**os.environ,'PATH':str(sdk/'bin')+':'+os.environ['PATH'],'LEAN_PATH':os.pathsep.join(map(str,[d]+([b/'joint'] if variant=='joined' else [])+parent))}
 files=('VersionStepCorrection VersionStepLaw StepLoopLaw FitVariant StageVariant PlanVariant ComparisonSingle ComparisonCommand Bridge FitPrior PlanPrior JointVariant JointPrior' if variant=='old' else 'VersionStepCorrection StepLoopLaw FitVariant StageVariant PlanVariant ComparisonSingle JointVariant Realized').split()
 for name in files:
  src=here/((('SelectedLoops' if variant=='joined' and name=='StepLoopLaw' else name))+'.lean')
  (d/(name+'.lean')).write_bytes(src.read_bytes())
  subprocess.run(['lean','-j1','-DwarningAsError=true','-o',name+'.olean',name+'.lean'],cwd=d,env=env,check=True)
 subprocess.run(['leanchecker',files[-1]],env=env,cwd=d,check=True)
