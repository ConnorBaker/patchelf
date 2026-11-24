"""Exercise shared pool indices in ELF64 little-endian GNU source and reopen each consumer."""
from pathlib import Path
import os, json, subprocess as sp, struct, hashlib, sys

def readers(p):
    b=p.read_bytes(); u=lambda fmt,off:struct.unpack_from('<'+fmt,b,off)
    o,=u('Q',40); st,n,_=u('HHH',58)
    ss=[u('IIQQQQIIQQ',o+i*st) for i in range(n)]
    dy=next(s for s in ss if s[1]==6); pool=ss[dy[6]][4]
    read=lambda i:[i,b[pool+i:b.index(0,pool+i)].decode()]
    rows=list(struct.iter_unpack('<QQ',b[dy[4]:dy[4]+dy[5]]))
    v=next(s for s in ss if s[1]==0x6ffffffe); vs={}
    f=v[4]
    while True:
        _,_,pr,_,nxt=u('HHIII',f); vs[read(pr)[1]]=pr
        if not nxt:break
        f+=nxt
    sy=next(s for s in ss if s[1]==11)
    api=[read(u('I',sy[4]+i*sy[9])[0]) for i in range(sy[5]//sy[9])]
    return dict(dynamic={str(t):[read(i) for tag,i in rows if tag==t] for t in [1,14,15,29]},
                version_file=vs,symbol_api=next(x for x in api if x[1]=='api'),pool=pool)

def main(w):
    d=w/'cross';d.mkdir(exist_ok=True)
    (d/'map').write_text('LIB_1 { global: api; local: *; };\n')
    for name,value in [('libold.so',17),('libalternate-provider.so',29)]:
        sp.run(['cc','-fPIC','-shared','-nostdlib','-x','c','-','-Wl,--version-script='+str(d/'map')+ ',-soname,'+name,'-o',d/name],input=f'int api(void){{return {value};}}'.encode(),check=True)
    source=d/'libclient.so'
    sp.run(['cc','-fPIC','-shared','-nostdlib','-x','c','-','-x','none','-L'+str(d),'-lold','-Wl,-rpath,libold.so,-soname,api','-o',source],input=b'extern int api(void); int invoke(void){return api();}',check=True)
    rd=readers(source); index=rd['dynamic']['29'][0][0]
    assert rd['dynamic']['1'][0][0]==rd['version_file']['libold.so']==index
    assert rd['dynamic']['14'][0]==rd['symbol_api']
    def obs(p):
        return int(sp.check_output([sys.executable,'-c','import ctypes as c,sys;print(c.CDLL(sys.argv[1]).invoke())',p],env=dict(os.environ,LD_LIBRARY_PATH=str(d))))
    out=[dict(op='source',file=readers(source),process=obs(source),sha=hashlib.sha256(source.read_bytes()).hexdigest())]
    for op in [['--set-rpath','$ORIGIN'],['--replace-needed','libold.so','libalternate-provider.so'],['--set-soname','libclient.so']]:
        for name in ['original','direct']:
            target=d/'published.so'
            p=sp.run([w/name,*op,'--output',target,source],capture_output=True)
            row=dict(op=op,editor=name,rc=p.returncode)
            if p.returncode:row['stderr']=p.stderr.decode()
            else:row.update(file=readers(target),process=obs(target),sha=hashlib.sha256(target.read_bytes()).hexdigest())
            out.append(row)
    print(json.dumps(out,indent=2))
    assert [x['process'] for x in out]==[17,17,17,29,29,17,17]
    a,b,c=[out[i]['file'] for i in [1,3,5]]
    assert a['dynamic']['1']==rd['dynamic']['1'] and a['version_file']==rd['version_file'] and a['dynamic']['29'][0][1]=='$ORIGIN'
    assert b['dynamic']['29']==rd['dynamic']['29'] and 'libalternate-provider.so' in b['version_file'] and b['dynamic']['1'][0][1]=='libalternate-provider.so'
    assert c['dynamic']['14'][0][1]=='libclient.so' and c['symbol_api']==rd['symbol_api']
if __name__=='__main__':main(Path.cwd())
