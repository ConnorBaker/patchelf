"""Check exact text of all executable comparison declarations against the selected sources."""
from pathlib import Path
import sys
d,b=map(Path,sys.argv[1:3]);src=d/'src';p=Path(__file__).resolve().parent/'proof'
pairs=[('stepFrom','stepFromNew','VersionFrames','VersionStepCorrection'),('worldFrom','worldFromNew','VersionFrames','SelectedLoops'),('versionSpans','versionSpansNew','VersionFrames','SelectedLoops'),('fitSource','fitVariant','FitPlanSource','FitVariant'),('stageFrom','stageVariant','CacheModeStage','StageVariant'),('actionSource','actionVariant','CacheModePlan','PlanVariant'),('licensedBuild','licensedVariant','CacheModePlan','PlanVariant'),('withPair','jointWithPair','CacheModeCommand','JointVariant')]
pairs+= [('publishPair','publishPairDirect','CacheModeSinglePass','ComparisonSingle')]
import re
def decl(text,n):
 # Limit to the requested top-level declaration. Comments/docs for the next declaration are excluded.
 m=re.search(r'^(?:theorem|def) '+n+r'\b.*?(?=^(?:def |theorem |end\b|/--|#print|private ))',text,re.M|re.S)
 assert m,n
 return m.group(0).strip()
for old,new,orig,module in pairs:
 f=b/'source'/(orig+'.lean')
 if not f.exists():f=src/(orig+'.lean')
 a=decl(f.read_text(),old);s=decl((p/(module+'.lean')).read_text(),new)
 for x,y,*_ in pairs:s=re.sub(r'\b'+y+r'\b',x,s)
 assert a==s,(old,new)
 print(old,new)
