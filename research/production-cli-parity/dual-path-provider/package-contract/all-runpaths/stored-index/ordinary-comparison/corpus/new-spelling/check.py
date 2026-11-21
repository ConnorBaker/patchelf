"""Check one literal first-NUL spelling in a fixed installed sample."""
import argparse
from collections import Counter
import json
from pathlib import Path
import struct
import subprocess as sp
import sys
import tempfile

sys.dont_write_bytecode=True
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from observe import digest, inspect, z

wanted=b'$ORIGIN/../lib'
upstream_sha='48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
needed_tags={1,14,15,29,0x7ffffffd,0x7fffffff,0x6ffffefa,0x6ffffefb,0x6ffffefc}
def positions(b,token):
    result=[];start=0
    while (i:=b.find(token,start))!=-1:
        result.append(i)
        start=i+1
    return result

def inventory(files):
    counts={};results=[]
    for item in files:
        p=Path(item['path']);b=p.read_bytes()
        assert digest(b)==item['sha256']
        d=inspect(b)
        pools=[b[o:o+n] for o,n in d['pool_span'][:2]]
        xs,ys=(positions(pool,wanted+b'\0') for pool in pools)
        common=sorted(set(xs).intersection(ys))
        active=d['active_digest'][0:2]==[digest(wanted)]*2
        results.append(dict(system=item['system'],kind=item['kind'],path=str(p),sha256=digest(b),
            linked=xs,mapped=ys,common=common,active_in_both=active,
            has_path_in_both=all(d['path_tags'][:2])))
    for system in ('nix','conda'):
        sub=[r for r in results if r['system']==system]
        counts[system]=dict(files=len(sub),paths=sum(r['has_path_in_both'] for r in sub),
            common=sum(bool(r['common']) for r in sub),
            common_with_path=sum(bool(r['common']) and r['has_path_in_both'] for r in sub),
            already_active=sum(r['active_in_both'] for r in sub),
            common_by_kind=dict(Counter(r['kind'] for r in sub if r['common'])))
    return dict(request=wanted.decode(),counts=counts,files=results)

def roles(b):
    d=inspect(b)
    roles=[]
    for off,(p,n) in zip(d['table_offset'],d['pool_span']):
        pool=b[p:p+n];refs=[]
        while True:
            k,v=struct.unpack_from('<QQ',b,off)
            if not k:break
            if k in needed_tags:refs.append([k,v,z(pool,v).hex()])
            off+=16
        roles.append(dict(pool=[p,n],refs=refs))
    return roles

selected_sha='24c5d45c323c4708c37ae4f0d29211352d25c00e5406c436d95a7b0a8ee3e768'

def compare(items,sdk,selected,upstream,tools=('stored','upstream','selected')):
    assert digest(upstream.read_bytes())==upstream_sha
    records=[]
    with tempfile.TemporaryDirectory(prefix='installed-new-path-') as tmp:
        if selected.suffix=='.zst':
            extracted=Path(tmp)/'editor'
            with extracted.open('wb') as f:sp.run(['zstd','-dc',selected],stdout=f,check=True)
            extracted.chmod(0o700)
            selected=extracted
        assert digest(selected.read_bytes())==selected_sha
        for system,name in [('nix','bash'),('conda','openssl')]:
            src,=[r for r in items if r['system']==system and Path(r['path']).name==name]
            assert bool(src['common'])==(system=='conda')
            path=Path(src['path']);before=path.read_bytes();before_roles=roles(before)
            original_path,=[r for r in before_roles[0]['refs'] if r[0] in (15,29)]
            old=bytes.fromhex(original_path[2])
            result=dict(source=src['path'],source_sha256=digest(before),original_size=len(before),
                        original_roles=before_roles,old_path=old.decode(),original_old_spelling_offsets=positions(before,old+b'\0'),operations={})
            for tool in tools:
                dst=Path(tmp)/tool;sentinel=b'unpublished';dst.write_bytes(sentinel)
                if tool=='stored':
                    argv=[sys.executable,here.parents[2]/'replay.py',sdk,'--apply',path,wanted.decode(),dst]
                else:
                    argv=[upstream if tool=='upstream' else selected,'--force-rpath','--set-rpath',wanted.decode(),'--output',dst,path]
                p=sp.run(argv,capture_output=True);out=dst.read_bytes()
                rec=dict(exit=p.returncode,diagnostic=p.stderr.decode().strip(),output_sha256=digest(out))
                if p.returncode:
                    assert p.returncode==1 and out==sentinel and rec['diagnostic']
                    if tool=='stored':assert system=='nix' and rec['diagnostic']=='no licensed common stored path index'
                    rec['destination_sentinel']=True
                else:
                    after_roles=roles(out)
                    rec.update(size=len(out),identical=before==out,roles=after_roles,
                               differing_bytes=sum(a!=b for a,b in zip(before,out)) if len(before)==len(out) else None,
                               old_spelling_offsets=positions(out,old+b'\0'))
                    for orig,after in zip(before_roles,after_roles):
                        assert [(k,t) for k,_,t in after['refs']]==[
                            (15,wanted.hex()) if k in (15,29) else (k,t) for k,_,t in orig['refs']]
                    i=original_path[1]
                    oldpos=before_roles[0]['pool'][0]+i
                    poolpos=after_roles[0]['pool'][0]+i
                    rec['original_file_coordinate_window_hex']=out[oldpos:oldpos+len(old)+1].hex()
                    rec['original_index_in_new_pool_window_hex']=out[poolpos:poolpos+len(old)+1].hex()
                result['operations'][tool]=rec
                assert digest(path.read_bytes())==src['sha256']
            records.append(result)
    return dict(request=wanted.decode(),upstream_source='2b4b49d36b62690860414dd127f567be4f1f3208',
                upstream_sha256=upstream_sha,selected_source='027bebb8545be85dd5e7c0b4a9b3732ae0ca28e6',
                selected_sha256=selected_sha,observations=records)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--compare',nargs=3,type=Path,metavar=('SDK_BIN','SELECTED','UPSTREAM'))
    args=p.parse_args()
    data=inventory(json.loads((here.parent/'manifest.json').read_bytes())['files'])
    if args.compare:
        sdk,selected,upstream=[v.resolve() for v in args.compare]
        data=compare(data['files'],sdk,selected,upstream)
    print(json.dumps(data,indent=1))
