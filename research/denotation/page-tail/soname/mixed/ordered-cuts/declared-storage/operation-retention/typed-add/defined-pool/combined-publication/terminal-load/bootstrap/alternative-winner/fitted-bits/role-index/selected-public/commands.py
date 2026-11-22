"""Use the existing original generators and relocated consumers at the selected public entry."""
from pathlib import Path
import argparse,gzip,hashlib,json,os,resource,runpy,subprocess,tempfile

HERE=Path(__file__).resolve().parent
def run(stage,sdk,native):
    packet=HERE.parents[1]/'string-origins'
    previous=json.loads(gzip.decompress((packet/'results.json.gz').read_bytes()))
    original=runpy.run_path(str(packet/'upstream.py'))
    compare=original['compare']
    # The shared harness calls MIXED/Run.lean; its usual wrapper uses process=false.
    # Use the selected product's exported main for actual argv dispatch.
    with tempfile.TemporaryDirectory(prefix='selected-index-commands-') as tmp:
        w=Path(tmp);(w/'Run.lean').write_text('import Patchelf.Main\n')
        compare.__globals__['MIXED']=w
        env=os.environ.copy()
        try:
            os.environ.pop('PATCHELF_DEBUG',None)
            out=compare(w,{'selected':native},{'indexedSelected':stage/'lib'},sdk/'lean')
        finally:
            os.environ.clear();os.environ.update(env)
    for name,record in out.items():
        if name.startswith(('selected-','original-')):
            assert record==previous[name],name
    return out
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ['stage','sdk','native']:p.add_argument(arg,type=Path)
    p.add_argument('--record',action='store_true')
    a=p.parse_args();resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    rows=run(a.stage.resolve(),a.sdk.resolve(),a.native.resolve())
    results=HERE/'commands.json.gz'
    if a.record:results.write_bytes(gzip.compress(json.dumps(rows,indent=2,sort_keys=True).encode(),mtime=0))
    else:assert rows==json.loads(gzip.decompress(results.read_bytes()))
    for k,v in rows.items():
        if k.startswith('indexedSelected-'):print(k,v['status'],v['size'],v.get('relocated',v.get('entryAndAliasStatus')))
