from pathlib import Path
import json,statistics,struct,sys
z=Path(sys.argv[1])
rd=lambda name:json.loads((z/(name+'.json')).read_text())
old,prior,new=map(rd,['prepare','prior','compare'])
report={}
for case,source in old.items():
    s=source['source'];result={}
    for mode,tag in [('ordinary',29),('forced',15)]:
        a,b,c=source[mode+'-old'],prior[case][mode+'-prior'],new[case][mode+'-new']
        assert a['sha']==b['sha']
        assert a['active']==c['active'] and a['dormant']==s['dormant']==c['dormant']
        assert c['active'][-1]==[tag,218,'$ORIGIN/libs'] and a['symbols']==s['symbols']==c['symbols']
        assert s['active'][-1][1]==205
        assert a['guest'][0]==c['guest'][0]==(46 if tag==15 else 127)
        assert a['guestWithProvider'][0]==c['guestWithProvider'][0]==source['sourceGuest'][0]==46
        original=(z/(case+'-'+mode+'-prior')).read_bytes()
        indexed=(z/(case+'-'+mode+'-new')).read_bytes()
        assert len(original)==len(indexed)
        changed=[i for i,(x,y) in enumerate(zip(original,indexed)) if x!=y]
        expect=[] if 'overlap' in case else [base+s['active'][-1][1]+i for base in [s['pool'][0],c['pool'][0]] for i in range(len(s['oldCopy']))]
        assert changed==expect and c['oldCopy']==(s['oldCopy'] if 'overlap' in case else '')
        result[mode]={'changedPhysicalBytes':changed,'before':b['sha'],'after':c['sha']}
    # Count the positions actually tested by the original spellingReads.
    names={name for tag,_,name in s['active'] if tag not in [15,29]}
    names.update(name for _,_,name in s['dormant']);names.update(n for _,n in s['symbols'])
    result['poolPositionTests']=s['pool'][2]*len(names);result['distinctSpellings']=len(names)
    report[case]=result
for a,b in [('remote','overlap'),('symbol-remote','symbol-overlap')]:
    x,y=[(z/(k+'.elf')).read_bytes() for k in [a,b]]
    assert len(x)==len(y) and sum(i!=j for i,j in zip(x,y))==1
report['timingsMs']={k:statistics.median([int(i)/1e6 for i in (z/(k+'-times')).read_text().splitlines()][1:]) for k in ['old','new']}
print(json.dumps(report,indent=2))
