"""Verify the exact selected-product transfer using the two archived graphs and tracked production sources."""
import argparse,gzip,hashlib,json,subprocess
from pathlib import Path
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--repo',required=True,type=Path);a=p.parse_args()
    here=Path(__file__).resolve().parent
    read=lambda name:json.loads(gzip.decompress((here/name).read_bytes()))
    git=lambda tag:subprocess.check_output(['git','-C',a.repo,'show',tag])
    hist=lambda tag:json.loads(gzip.decompress(git(tag)))
    q='research/production-cli-parity/grow-eof-dispatch/section-readings/program-readings/joined-0834265e/common-command/on-31d92'
    selected=hist('2741be5814542818603565736f072a2d72966f89:'+q+'/bindings.json.gz')
    now=read('selected.json.gz');info=json.loads((here/'result.json').read_text())
    route=(here/'origin.txt').read_text().strip()
    source=hist(route)
    oldfacets=hist(route.rsplit('/',1)[0]+'/facets.json.gz')
    oldSources=hist(route.rsplit('/',1)[0]+'/sources.json.gz')
    source=source.get('nodes',source)
    assert set(now)==set(source)
    shared=0
    for k,r in now.items():
        s=source[k]
        assert oldfacets[k]==r['facets'] and hashlib.sha256(oldSources[k].encode()).hexdigest()==r['source']
        assert r['source']==s['source'] and r['facets']['.olean']==(s.get('artifact') or s['artifacts']['.olean']) and r['direct']==s['deps'],k
        assert all(now[d]['facets']['.olean']==h for d,h in r['direct'].items())
        if k.startswith('Patchelf.'):
            path='lean/'+k.replace('.','/')+'.lean'
            assert hashlib.sha256(git(info['source']+':'+path)).hexdigest()==r['source']
        if k in selected and k not in ['ModeVirtualFrame','ModeChain']:
            old=selected[k]; assert r['source']==old['source'] and r['facets']=={'.olean':old['artifact'],**old['facets']} and r['direct']==old['direct'];shared+=1
    assert shared==info['sharedSelected']
    assert now['ModeChain']['source']==selected['ModeChain']['source'] and now['ModeChain']['facets']['.olean']==selected['ModeChain']['artifact']
    assert now['ModeChain']['direct']!=selected['ModeChain']['direct']
    assert now['ModeVirtualFrame']['source']!=selected['ModeVirtualFrame']['source']
    def visit(n,seen):
        if n in seen:return
        seen.add(n)
        for dep in now[n]['direct']:visit(dep,seen)
    seen=set();visit('OrdinaryCacheSource',seen);assert seen==now.keys()
    assert len(now)==info['modules'] and 'Patchelf.Elf.ByteRoundtrip' not in now
    assert sum(len(r['direct'])for r in now.values())==info['direct']
    assert sum(len(r['facets'])+1 for r in now.values())==info['sourceAndFacets']
    print('PASS',len(now),'modules;',info['direct'],'direct imports;',shared,'exact prior bindings')
if __name__=='__main__':main()
