"""Alternate two hash-checked native drivers on the same core and input schedule."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import random
import statistics as stats
import struct
import subprocess

p=argparse.ArgumentParser()
for key in ('build','cases','report'):p.add_argument('--'+key,type=Path,required=True)
p.add_argument('--cpu',type=int,required=True)
p.add_argument('--pairs',type=int,default=12)
a=p.parse_args()
os.sched_setaffinity(0,{a.cpu})
here=Path(__file__).resolve().parent
known=json.loads((here.parent/'result.json').read_text())['inputSHA']
bindings=json.loads((a.build/'bindings.json').read_text())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for exe in ['prior','parsed']:assert sha(a.build/exe)==bindings[exe]['Driver']['binary']
mutant=bytearray((a.cases/'init').read_bytes());struct.pack_into('<I',mutant,0x1b8,97)
(a.cases/'other-pool').write_bytes(mutant)
for name, digest in known.items():assert sha(a.cases/name)==digest,name
ok='ok'; overlap='Patchelf.Elf.ValidateFailure.sectionsOverlapping'
bounds='Patchelf.Elf.ValidateFailure.parseFailed (Patchelf.Elf.ParseError.dynsymOffsetOutOfBounds)'
invalid='Patchelf.Elf.ValidateFailure.isValidFailed'
groups=[
 ('OS40 default',['-','-'],['40','out40'],[ok,ok]),
 ('OS43 default',['-','-'],['43','out43'],[ok,ok]),
 ('init default',['-','-'],['init','init-out'],[ok,ok]),
 ('declared overlap',['-','-'],['overlap','init-out'],[overlap,ok]),
 ('named pool error',['-','-'],['other-pool','init'],[bounds,ok]),
 ('elected 4/4',['4','4'],['other-pool','init'],[invalid,ok]),
 ('elected 4/17',['4','17'],['other-pool','init'],[ok,ok]),
 ('elected non-STRTAB',['3','17'],['other-pool','init'],[invalid,invalid])]
def run(group,tag,n):
    _, indices, names, expected=group
    out=subprocess.check_output([a.build/tag,str(n),*indices,*(a.cases/name for name in names)],text=True).splitlines()
    assert out[:-1]==expected,(group,tag,out)
    accepted,ns=map(int,out[-1].split())
    assert accepted==sum(expected[i%len(names)]==ok for i in range(n))
    return ns
counts={}
for group in groups:
    # Untimed process setup and file reads precede a calibration of both variants.
    prior=run(group,'prior',8);parsed=run(group,'parsed',8)
    n=max(16,min(500000,round(8*100_000_000/min(prior,parsed))))
    counts[group[0]]=n+(n%2)
rng=random.Random(599); vals={g[0]:[] for g in groups}
# Balance which variant runs first for every group; shuffle group visitation.
for round_ in range(a.pairs):
    order=groups.copy();rng.shuffle(order)
    for group in order:
        n=counts[group[0]]
        seq=['prior','parsed'] if (groups.index(group)+round_)%2==0 else ['parsed','prior']
        row={'round':round_,'order':seq,'calls':n}
        for tag in seq:row[tag]=run(group,tag,n)
        vals[group[0]].append(row)
result={}
for group in groups:
    name,indices,files,diags=group; r=vals[name]
    ratios=[x['parsed']/x['prior'] for x in r]
    def iqr(seq): return [round(x,5) for x in stats.quantiles(seq,n=4,method='inclusive')[::2]]
    result[name]={'files':files,'indices':indices,'outcomes':diags,'callsPerBatch':counts[name],
                  'priorMedianUs':round(stats.median([x['prior']/x['calls']/1000 for x in r]),3),
                  'parsedMedianUs':round(stats.median([x['parsed']/x['calls']/1000 for x in r]),3),
                  'pairedRatioMedian':round(stats.median(ratios),5),'pairedRatioIQR':iqr(ratios),
                  'pairedRatioRange':[round(min(ratios),5),round(max(ratios),5)],
                  'parsedFasterPairs':sum(x<1 for x in ratios),'rawNs':r}
cpu=Path(f'/sys/devices/system/cpu/cpu{a.cpu}/cpufreq')
meta={f:(cpu/f).read_text().strip() for f in ['cpuinfo_max_freq','scaling_governor'] if (cpu/f).exists()}
a.report.write_text(json.dumps({'pinnedCPU':a.cpu,'cpuFrequencyPolicy':meta,'pairs':a.pairs,
              'drivers':{t:bindings[t]['Driver']['binary'] for t in ['prior','parsed']},'cases':result},indent=2)+'\n')
for n,v in result.items():print(n,v['priorMedianUs'],v['parsedMedianUs'],v['pairedRatioMedian'],v['pairedRatioIQR'],v['parsedFasterPairs'])
