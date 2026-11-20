"""Independently follow GNU version needs and intervene on their physical bytes."""
import argparse,hashlib,json,os,shutil,struct,subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__);p.add_argument('out',type=Path);a=p.parse_args().out
j=json.loads((a/'report.json').read_bytes());sha=lambda x:hashlib.sha256(x).hexdigest()
def view(data):
    pht,=struct.unpack_from('<Q',data,32);sht,=struct.unpack_from('<Q',data,40)
    pw,pn,sw,sn=struct.unpack_from('<HHHH',data,54)
    ph=[struct.unpack_from('<II6Q',data,pht+i*pw) for i in range(pn)]
    ss=[struct.unpack_from('<II4QII2Q',data,sht+i*sw) for i in range(sn)]
    dyn,=[h for h in ph if h[0]==2]
    d={}
    for off in range(dyn[2],dyn[2]+dyn[5],16):
        t,v=struct.unpack_from('<QQ',data,off)
        if not t:break
        d[t]=v
    def file(addr):
        h,=[h for h in ph if h[0]==1 and h[3]<=addr<h[3]+h[5]];return h[2]+addr-h[3]
    s,=[s for s in ss if s[1]==0x6ffffffe]
    start=file(d[0x6ffffffe]); assert start==s[4] and s[3]==d[0x6ffffffe]
    base=file(d[5]);pool=data[base:base+d[10]];count=d[0x6fffffff];size=s[5];end=start+size
    def str_at(idx):
        if idx>=len(pool):raise ValueError('string exceeds declared extent')
        term=pool.index(0,idx);return pool[idx:term].decode(errors='backslashreplace')
    roles=[];pos=start
    try:
        for i in range(count):
            if pos+16>end:raise ValueError('parent exceeds declared extent')
            v,n,fp,aux,nxt=struct.unpack_from('<HHIII',data,pos)
            if v!=1:raise ValueError('bad vn_version '+str(v))
            row=dict(offset=pos-start,count=n,library=str_at(fp),aux=aux,next=nxt,names=[]);roles.append(row)
            c=pos+aux
            for k in range(n):
                if c+16>end:raise ValueError('auxiliary exceeds declared extent')
                _,flags,other,name,step=struct.unpack_from('<IHHII',data,c)
                row['names'].append([c-start,str_at(name),other,flags]);c+=step
                if not step and k+1<n:raise ValueError('early auxiliary terminator')
            pos+=nxt
        error=None
    except (ValueError,struct.error) as e:error=str(e)
    return start,size,dict(start=start,size=size,sha=sha(data[start:end]),roots=count,roles=roles,error=error)
def client(target,file,folder):
    cli=Path(j['sources']['cli']['path']);env={**os.environ,'LD_DEBUG':'libs','NIX_CONF_DIR':str(folder/'no-nix-conf'),'NIX_USER_CONF_FILES':'/dev/null','HOME':str(folder/'home')}
    for key in ['NIX_CONFIG','LD_PRELOAD','LD_LIBRARY_PATH','LD_AUDIT']:env.pop(key,None)
    if target=='lib':env['LD_PRELOAD']=str(file)
    r=subprocess.run([file if target=='cli' else cli,'--extra-experimental-features','nix-command','--offline','--store','dummy://','store','info','--json'],env=env,capture_output=True,timeout=30)
    lines=r.stderr.decode(errors='backslashreplace').splitlines()
    return dict(rc=r.returncode,stdout=r.stdout.decode(),loads=[x.split('calling init: ',1)[1] for x in lines if 'calling init: ' in x and any(n in x for n in ['/libnixstore.so.2.36.0','/libseccomp.so.2'])],errors=[x[x.index('version '):] for x in lines if 'version ' in x and 'not found' in x][:5])
result={}
for target in ['cli','lib']:
    name=Path(j['sources'][target]['path']).name
    orig=(a/('original-'+target)/name).read_bytes();o,n,sem=view(orig)
    result[target]={'original':sem,'cases':{}}
    for editor in ['cpp','1c9bcc72','c49d2ae8']:
        for kind in ['fitting','growing']:
            label=target+'-'+editor+'-'+kind;d=a/label;file=d/name;src=file.read_bytes();at,sz,v=view(src)
            obs={'target':v,'src_to_out_bytes_changed_in_version_table':sum(x!=y for x,y in zip(orig[o:o+n],src[at:at+sz]))}
            if editor!='cpp':
                assert n==sz
                for direction,left,lbase,right,rbase in [('restored',src,at,orig,o),('inverse',orig,o,src,at)]:
                    base=d/direction;base.mkdir();(base/'providers').symlink_to(d/'providers',target_is_directory=True)
                    data=bytearray(left);data[lbase:lbase+sz]=right[rbase:rbase+sz];new=base/name;new.write_bytes(data);new.chmod(0o755)
                    obs[direction]=dict(sha256=sha(data),client=client(target,new,base))
            result[target]['cases'][label]=obs
(a/'version.json').write_text(json.dumps(result,indent=2)+'\n')
for target,item in result.items():
 for key,row in item['cases'].items():print(key,row['src_to_out_bytes_changed_in_version_table'],row['target']['error'],[(k,row[k]['client']['rc']) for k in ['restored','inverse'] if k in row],flush=True)
