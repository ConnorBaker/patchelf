"""Verify saved verdicts and byte-level comparisons on every actual replay output."""
import argparse
import json
from pathlib import Path
from observe import roles
from replay import sha

p=argparse.ArgumentParser(description=__doc__)
for name in ('nix','c49','dd6a','cpp','installed','installed_dd6a','out'):
    p.add_argument(name,type=Path)
a=p.parse_args()
summaries={}
for root in [a.c49,a.dd6a,a.cpp]:
    report=json.loads((root/'result.json').read_text())
    assert report['lean_reads_checked']==72 and len(report['cases'])==12
    count=0
    for name,case in report['cases'].items():
        storage,layout,action=name.split('/')
        source=root/'lib'/(storage+('-roots-first' if layout=='roots-first' else '')+'.so')
        target=root/(name.replace('/','-')+'.so')
        data=source.read_bytes()
        section=roles(data)['linked']
        pool=data[section[3]:section[3]+section[4]]
        assert (b'libdest.so\0' in pool)==(storage=='stored')
        assert b'libextended-new-provider.so\0' not in pool
        assert case['source']==sha(source) and case['output']==sha(target) and case['status']==0
        assert all(r['match'] for r in case['roles'].values())
        changed=action!='missing-input'
        expected=[37,['libdest.so','libother.so']] if changed else [17,['libfrom.so','libother.so']]
        assert all(v==[0,expected] for v in case['loader'].values())
        assert all(v==[0,[17,['libfrom.so','libother.so']]] for v in case['original_loader'].values())
        for role in case['roles'].values():
            assert role['before']['positions']==([[0,[16]],[32,[48,64]]] if layout=='gnu' else [[0,[32]],[16,[48,64]]])
            assert (role['before']['demands']!=role['after']['demands'])==changed
        count+=changed
    summaries[report['editor']]=dict(changed=count,unchanged_requests=12-count)
source=a.nix.read_bytes()
src=roles(source)['linked']
reports=[]
for root in [a.installed,a.installed_dd6a]:
    r=json.loads((root/'result.json').read_text())
    assert r['source']==sha(a.nix) and r['lean_reads']==12
    for name,c in r['cases'].items():
        t=root/('nix-'+name);dst=t.read_bytes();out=roles(dst)['linked']
        assert c['rc']==0 and c['output']==sha(t) and c['client_rc']==0 and c['loaded_alias']
        assert json.loads(c['client_stdout'])=={'trusted':True,'url':'dummy://'}
        for v in c['roles'].values():
            assert v['match']
            rows=v['before']['demands']
            assert len(rows)==4 and sum(len(row[2]) for row in rows)==24
            assert rows[0][1]==r['old'] and len(rows[0][2])==16 and v['after']['demands'][0][1]==r['new']
            assert {s.strip("`'") for s in c['checks']}=={a[3] for a in rows[0][2]}
        assert src[:3]==out[:3]==(71396,448,4)
        off,n=src[:2]
        diff=[i for i in range(n) if source[off+i]!=dst[off+i]]
        assert diff==[4,5,6]
        reports.append(dict(editor=c['editor'],source=r['source'],target=sha(t),table_offset=off,table_size=n,changed_bytes=diff))
assert (a.installed/'nix-lean').read_bytes()==(a.installed_dd6a/'nix-lean').read_bytes()
assert all(f.read_bytes()==(a.c49/f.name).read_bytes() for f in a.dd6a.glob('*.so'))
a.out.write_text(json.dumps(dict(fixtures=summaries,installed=reports,identical_lean_outputs=13),indent=2)+'\n')
