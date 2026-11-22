from paired import *
from collections import Counter
rel=g/'operation-retention';pe=rel/'original-load-tail/installed-unload/prewrite/combined-49b/suite';vm=load(rel/'typed-add/defined-pool/combined-publication/terminal-load/results.json.gz')
get=lambda f:load(o/f)
rnow=get('rpath.json.gz')['files'];rsel=load(prev/'installed.json.gz')['files'];re3=load(pe/'rpath.json.gz')['files']
def rcount(compare):
 return dict(previousSuccess=sum(not x['commands']['candidate']['exit'] for x in compare),
             same=sum(x['commands']['candidate']==y['commands']['candidate'] for x,y in zip(compare,rnow)),
             stayedSuccessfulChanged=[i for i,(x,y) in enumerate(zip(compare,rnow)) if not x['commands']['candidate']['exit'] and not y['commands']['candidate']['exit'] and x['commands']['candidate']!=y['commands']['candidate']],
             newlyAccepted=[i for i,(x,y) in enumerate(zip(compare,rnow)) if x['commands']['candidate']['exit'] and not y['commands']['candidate']['exit']])
a=get('add.json.gz');e=load(pe/'add.json.gz')
s=get('suite.json.gz');nix=get('nix-consumers.json.gz');case=get('case61.json.gz')
assert all(x['editors']['candidate']['requested'] for x in a)
eo=get('extra.json');ex=load(prev/'extra-candidate.json.gz')
repeat=lambda name:sum(x==y for x,y in zip(get(name),load(prev/('interior.json' if name=='hole.json' else 'cache.json.gz'))))
report=dict(product=(d/'rev').read_text().strip(),named=dict(official=Counter(s['official'].values()),repository=Counter(s['local'].values()),property=s['property'],rc=s['exit'],sameSelected=s['same']),installedForce=dict(success=sum(not x['commands']['candidate']['exit'] for x in rnow),selected=rcount(rsel),e3ba=rcount(re3)),installedAdd=dict(accepted=len(a),exactE3ba=sum(x['editors']['candidate']['sha']==y['editors']['candidate']['sha'] for x,y in zip(a,e)),exactSelected=sum(x['editors']['candidate']['sha']==x['editors']['selected']['sha'] for x in a),actual10andWithdrawalMatch=get('dso.json.gz')==load(pe/'dso.json.gz')),residual36=get('residual.json.gz')['matched'],case61=dict(eightMatchVM=all(v==vm['role-cases']['cases'][k] for k,v in case['cases'].items()),sourceSpans=case['spans'],nixFiveMatchVM=nix==vm['nix']),extra17=dict(equalSelected=sum(x==y for x,y in zip(eo,ex)),equalE3ba=eo==get('extra-e3ba.json'),statusUnchangedSelected=all(x['status']==y['status'] for x,y in zip(eo,ex))),forceLibraryAPI=get('force-clients.json.gz'),cache9ExactSelected=repeat('cache9.json'),hole12ExactSelected=repeat('hole.json'),foreignMatched=get('foreign.json')==load(pe/'foreign.json'),seconds={k:float((d/(k+'.seconds')).read_text()) for k in ('named','rpath','archive')})
put('summary.json.gz',report)
print({k:v for k,v in report.items() if k not in ['forceLibraryAPI','named']})
