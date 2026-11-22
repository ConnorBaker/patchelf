"""Check the six previous caller variants, with independent bindings for same-named modules."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
from measure import size,source_path

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def extra(work,source,selected,sdk,manifest,available):
    from replay import FLAGS,HERE,invoke,copy
    results={};caches={}
    ext=['.olean','.olean.server','.olean.private','.ir']
    for kind in ['class','structural','trailer','stored','inlineWire','inlineEncoded']:
        stage=work/('view-'+kind);stage.mkdir()
        old=manifest['records'];tiers=manifest['sources'][kind]
        roots={
          'class':['ClassPublic','NoClassEffect','ClassWitness','LogCase'],
          'structural':['ChoiceValidity','ClassPublic','NoClassEffect','ClassWitness','OriginalCase'],
          'trailer':['ChoiceValidity'],'stored':['StoredOriginal','FirstCandidate','EncodedValidity','ValidatedFirst','ValidityCases','ProfileCases'],
          'inlineWire':['ChoiceValidity'],'inlineEncoded':['EncodedValidity']}[kind]
        graph={};todo=set(tiers)
        def build(n):
            if n=='Repair':return None
            rec=old[tiers[n]+'/'+n];deps=[child for child in rec['direct'] if child!='Repair']
            home=source/tiers[n]/source_path(n);f=source_path(n);dest=stage/f
            ref=selected/f
            if n=='PreferredValid' and tiers[n]=='trailer':
                text=home.read_text();start=text.index('      right\n      have fixed');end=text.index('\n    · cases h',start)
                oldproof='    · cases h\n'+text[start:end]
                newproof='    · rename_i fixed _\n      cases h\n      exact .inr fixed.property'
                assert oldproof in text
                dest.write_text(text.replace('import Repair\n','').replace(oldproof,newproof))
            elif n=='PreferredValid' or tiers[n]=='lib':
                if ref.exists():copy(ref,dest)
                else:copy(home,dest)
            else:
                assert sha(home)==rec['sourceSHA'],n;copy(home,dest)
            src=sha(dest)
            key=(n,src,tuple((d,graph[d]['facets']['.olean']) for d in deps))
            shared=available.get(n)
            if shared and src==shared['sourceSHA'] and all(d in available and graph[d]['facets']==available[d]['facets'] for d in deps):
                facets=shared['facets']
                for e in facets:copy(ref.with_suffix(e),dest.with_suffix(e))
            elif key in caches:
                prev=caches[key];facets=prev[1]
                for e in facets:copy(prev[0].with_suffix(e),dest.with_suffix(e))
            else:
                invoke(stage,sdk,sdk/'lean',*FLAGS,'-o',f.with_suffix('.olean'),f)
                facets={e:sha(dest.with_suffix(e)) for e in ext if dest.with_suffix(e).is_file()}
            selectedDeps=[Path(x) for x in invoke(stage,sdk,sdk/'lean','--deps',f).splitlines() if not Path(x).is_relative_to(sdk.parent)]
            assert selectedDeps==[(stage/source_path(d)).with_suffix('.olean') for d in deps],n
            for d,fd in zip(deps,selectedDeps):assert sha(fd)==graph[d]['facets']['.olean'],n
            caches[key]=(dest,facets)
            return dict(sourceSHA=src,direct=deps,facets=facets,physical=len(dest.read_text().splitlines()))
        with ThreadPoolExecutor(3) as pool:
            while todo:
                ready=sorted(n for n in todo if set(old[tiers[n]+'/'+n]['direct'])<=(set(graph)|{'Repair'}))
                assert ready
                for n,r in zip(ready,pool.map(build,ready)):
                    if r:graph[n]=r
                todo.difference_update(ready)
        for n in roots:invoke(stage,sdk,sdk/'leanchecker',n)
        results[kind]={'roots':{n:size(graph,[n]) for n in roots},'all':size(graph,roots)}
    return results
