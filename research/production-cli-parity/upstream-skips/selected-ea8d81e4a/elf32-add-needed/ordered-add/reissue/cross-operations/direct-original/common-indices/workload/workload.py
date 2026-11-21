"""Count list visits on actual exported offers. Excludes acquisition and publication."""
from pathlib import Path
import json
from collections import defaultdict

def visits(seq, accepts):
    k = 0
    for k, x in enumerate(seq, 1):
        if accepts(x):
            return k, True
    return k, False

def analyze(path):
    roles = json.loads(path.read_bytes())
    sites = defaultdict(list)
    prefix, position_visits, first_only, full, suffix_copies, ids = [], 0, 0, 0, 0, 0
    fallback = path.name.startswith("suffix.")
    prior = {k:{'exact':0,'suffix':0,'eligible':True} for k in ('cee','393ead')}
    for role in roles:
        names = [s for _,s in role['original']]
        for goal,(pos,(old,options)) in zip(role['goals'],role['demands'],strict=True):
            for mode, counts in prior.items():
                if counts['eligible']:
                    k, ok = visits(names, lambda s: s == goal)
                    counts['exact'] += k
                    if not ok and mode == '393ead':
                        k, ok = visits(names, lambda s: bytes(s).endswith(bytes(goal)))
                        counts['suffix'] += k
                    counts['eligible'] = ok
            k,_ = visits(names,lambda s:s == goal)
            first_only += k
            full += len(names)
            if fallback:
                suffix_copies += sum(len(goal) for n in names if len(n)>=len(goal))
            ids += len(options)
            k,found = visits(reversed(prefix),lambda p:p==pos)
            position_visits += k
            if not found:
                prefix.append(pos)
            sites[pos].append((old,options))
    probes = membership = 0
    for pos in prefix:
        regs = sites[pos]
        current,first = regs[0]
        assert all(c == current for c,_ in regs)
        for n in [current,*first]:
            probes += 1
            passed = True
            for _,opts in regs:
                k,ok = visits(opts,lambda i:i==n)
                membership += k
                if not ok:
                    passed=False
                    break
            if passed:
                break
        else:
            break
    d = sum(len(r['demands']) for r in roles)
    return dict(priorOrderedNameSearch=prior,roleCounts=[len(r['original'])for r in roles], unique=len(prefix),demands=d,oldFindNameVisits=first_only,
                exactScans=full,suffixTests=(full if fallback else 0),potentialExtractBytes=suffix_copies,
                offeredInts=ids,eraseDupsPosEq=position_visits,groupFilterFullBudget=d*len(prefix),
                actualCandidateTrialsNoExtraHold=probes,actualIntMembershipNoExtraHold=membership)
if __name__ == '__main__':
    results={f.name.removesuffix('.demands.json'):analyze(f) for f in sorted(Path('.').glob('*.demands.json'))}
    Path('workload.json').write_text(json.dumps(results,indent=2)+'\n')
    for n in ('sole.witnessed.split.replace','suffix.witnessed.split.replace','suffix.add-needed-anchor.2.suffix','sole.witnessed.no-common.replace'):
        print(n,results[n])
