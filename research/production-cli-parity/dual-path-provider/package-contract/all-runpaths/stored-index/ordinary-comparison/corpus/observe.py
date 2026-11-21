"""Read original package files, with no search of store directories or package installation."""
import argparse, collections, gzip, hashlib, json, struct
from pathlib import Path

here = Path(__file__).resolve().parent
base = next(p for p in here.parents if p.name == 'production-cli-parity')
digest = lambda b: hashlib.sha256(b).hexdigest()
conda_files = {
    'bzip2':['bin/bzip2','lib/libbz2.so.1.0.8'], 'ncurses':['bin/clear','bin/infocmp'],
    'openssl':['bin/openssl','lib/libcrypto.so.3','lib/libssl.so.3'],
    'python':['bin/python3.12','lib/libpython3.12.so.1.0'], 'zstd':['bin/zstd','lib/libzstd.so.1.5.7'],
    'tk':['bin/tclsh8.6','bin/wish8.6','lib/libtcl8.6.so'], 'libffi':['lib/libffi.so.8.2.0'],
    'libzlib':['lib/libz.so.1.3.2'], 'libsqlite':['lib/libsqlite3.so.3.53.2'],
    'libexpat':['lib/libexpat.so.1.12.1'], 'libuuid':['lib/libuuid.so.1.3.0'],
    'libstdcxx':['lib/libstdc++.so.6.0.34']}
def z(b,i):
    return b[i:b.index(0,i)]
def inspect(b):
    if b[:6] != b'\x7fELF\x02\x01':
        raise ValueError('outside ELF64 little-endian profile')
    typ,mach,_,_,ph,sh,_,_,pe,pn,se,sn,si=struct.unpack_from('<HHIQQQIHHHHHH',b,16)
    ps=[struct.unpack_from('<IIQQQQQQ',b,ph+i*pe) for i in range(pn)]
    ss=[struct.unpack_from('<IIQQQQIIQQ',b,sh+i*se) for i in range(sn)]
    def payload(s):return b[s[4]:s[4]+s[5]]
    strs=payload(ss[si])
    def one(xs):
        x,=xs
        return x
    t=one(p for p in ps if p[0]==2)
    dy=one(s for s in ss if s[1]==6)
    linked=ss[dy[6]]
    assert linked[1]==3
    named=one(s for s in ss if z(strs,s[0])==b'.dynstr')
    nd=one(s for s in ss if z(strs,s[0])==b'.dynamic')
    def rows(pos,size):
        out=[]
        for i in range(pos,pos+size-15,16):
            k,v=struct.unpack_from('<QQ',b,i)
            if k==0:return out
            out.append((k,v))
        raise ValueError('no active terminator')
    rt,sec,cpp=rows(t[2],t[5]),rows(dy[4],dy[5]),rows(nd[4],nd[5])
    def back(va,length):
        return one({p[2]+va-p[3] for p in ps if p[0]==1 and p[3]<=va and va+length<=p[3]+p[5]})
    assert back(t[3],t[5])==t[2]
    va=one(v for k,v in rt if k==5);size=one(v for k,v in rt if k==10)
    origin=back(va,size)
    coords=[(linked[4],linked[5]),(origin,size),(named[4],named[5])]
    def observe(rs,span):
        p,n=span
        return [(k,v,z(b[p:p+n],v)) for k,v in rs if k in (15,29)]
    roles=[observe(rs,sp) for rs,sp in zip([sec,rt,cpp],coords)]
    def active(role):return next((v for k,_,v in reversed(role) if k==29),role[-1][2] if role else None)
    a=[active(r) for r in roles];last=[r[-1][2] if r else None for r in roles]
    kinds=[[k for k,_,_ in r] for r in roles]
    prior=any(k==29 and 15 in kinds[1][i+1:] for i,k in enumerate(kinds[1]))
    ninth=(prior and last[0] is not None and last[0]==last[1]==a[2] and a[0]!=last[0] and a[1]==last[0])
    interp=any(p[0]==3 for p in ps)
    return dict(elf_type=typ,machine=mach,has_interp=interp,
                table_offset=[dy[4],t[2],nd[4]],pool_span=coords,path_tags=kinds,
                active_digest=[digest(x) if x is not None else None for x in a],
                last_digest=[digest(x) if x is not None else None for x in last],
                duplicate=any(len(k)>1 for k in kinds),run_before_rpath=prior,
                different_pool_origin=len({o for o,_ in coords})>1,
                different_pool_extent=len(set(coords))>1,ninth=ninth)
def sample(prefix):
    src=json.loads(gzip.decompress((base/'installed-nix-version-needs/requests.json.gz').read_bytes()))['sources']
    inputs=[];excluded=[]
    def add(system,path,kind,source,expected=None,distributed=None):
        inputs.append((system,Path(path),kind,source,expected,distributed))
    for key,kind in [('cli','executable'),('lib','DSO')]:
        v=src[key];add('nix',v['path'],kind,'installed-nix-version-needs/'+key,v['sha256'])
    bash=Path('/nix/store/czx7cscpnqqmc9nwmbpnv2zcvck64mmf-bash-5.3p20/bin/bash')
    add('nix',bash,'executable','installed_bash.py','7645d8a9d01ee94760f41a829ed77efd1fc248ad8ce55c5f4cc326761710d519')
    for key,v in src.items():
        dirs=list(map(Path,v['declared']['path'].split(':')))
        for name in v['declared']['needed']:
            path=next((d/name for d in dirs if (d/name).is_file()),None)
            if path is not None:
                add('nix',path,'loader' if name.startswith('ld-linux') else 'DSO','recorded '+key+' direct dependency')
    for pkg,names in conda_files.items():
        items=[p for p in (prefix/'conda-meta').glob(pkg+'-*.json') if json.loads(p.read_bytes())['name']==pkg]
        if len(items)!=1:raise ValueError(f'expected one installed package record for {pkg}')
        meta=json.loads(items[0].read_bytes())
        records={r['_path']:r for r in meta['paths_data']['paths']}
        for name in names:
            r=records.get(name)
            if not r:
                excluded.append([pkg+'/'+name,'outside installed package file list']);continue
            add('conda',prefix/name,'executable' if name.startswith('bin/') else 'DSO',
                items[0].name,r['sha256_in_prefix'],r['sha256'])
    assert len(inputs)<=64
    files=[];seen={}
    for system,path,kind,source,expected,distributed in inputs:
        rp=path.resolve(strict=True)
        if rp in seen:
            excluded.append([str(path),'same real path as '+str(rp)]);continue
        b=rp.read_bytes();h=digest(b)
        if expected and h!=expected:raise ValueError('installed digest mismatch: '+str(rp))
        seen[rp]=h
        if any(h==f['sha256'] for f in files):
            excluded.append([str(path),'same content hash']);continue
        row=dict(system=system,kind=kind,path=str(rp),source=source,sha256=h,**inspect(b))
        if distributed:row['distributed_sha256']=distributed
        files.append(row)
    counts={}
    for system in ['conda','nix']:
        subset=[f for f in files if f['system']==system]
        counts[system]=dict(total=len(subset),kind=dict(collections.Counter(f['kind'] for f in subset)),
            paths=dict(sorted(collections.Counter(str(f['path_tags'][1]) for f in subset).items())),
            **{key:sum(f[key] for f in subset) for key in ['duplicate','run_before_rpath','different_pool_origin','different_pool_extent','ninth']})
    return dict(counts=counts,files=files,excluded=excluded)
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--prefix',type=Path,default=Path.home()/'.mamba/envs/handheld')
    args=parser.parse_args()
    result=sample(args.prefix)
    print('{"counts":'+json.dumps(result['counts'],indent=2)+',"files":[')
    print(',\n'.join(json.dumps(row,separators=(',',':')) for row in result['files']))
    print('],"excluded":'+json.dumps(result['excluded'],indent=2)+'}')
