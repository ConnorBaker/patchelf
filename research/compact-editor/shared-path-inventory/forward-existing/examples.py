from pathlib import Path
import ctypes, hashlib, json, os, shutil, struct, subprocess,sys

def run(*args, **kw):
    return subprocess.run(args, capture_output=True, **kw)

def layout(path):
    b=path.read_bytes()
    shoff, = struct.unpack_from('<Q',b,40)
    row,num,idx=struct.unpack_from('<HHH',b,58)
    ss=[struct.unpack_from('<IIQQQQIIQQ',b,shoff+i*row) for i in range(num)]
    d=next(x for x in ss if x[1]==6)
    s=ss[d[6]]
    values=list(struct.iter_unpack('<QQ',b[d[4]:sum(d[4:6])]))
    tag,i=next((tag,i) for tag,i in values if tag in (15,29))
    return {'tag':tag,'base':s[4],'size':s[5],'index':i,'value':b[s[4]+i:b.index(0,s[4]+i)].decode()}

def probe(path,nix):
    code='''import ctypes as c,sys,json
f=c.CDLL(sys.argv[1])
if sys.argv[2]=="nix":
    f.zlibVersion.restype=c.c_char_p
    print(json.dumps(f.zlibVersion().decode()))
else: print(json.dumps([f.bound(),f.runtime_byte()]))
'''
    return json.loads(run(sys.executable,'-c',code,path,'nix' if nix else 'gnu',check=True).stdout)

def result(exe,args,source,out,nix=False):
    out.write_bytes(b'hold')
    r=run(exe,*args,'--output',out,source)
    if r.returncode:
        assert out.read_bytes()==b'hold'
        return dict(rc=r.returncode,stderr=r.stderr.decode().strip())
    orig=layout(source)
    body=out.read_bytes()
    return dict(rc=0,stdout=r.stdout.decode().strip(),pos=layout(out),sha=hashlib.sha256(body).hexdigest(),
                observed=probe(out,nix),old_raw=body[orig['base']+orig['index']:orig['base']+orig['index']+len(orig['value'])+1].hex())

def main(work):
    tools=[work/'original',work/'direct']
    data=[]
    def record(label,src,args,nix=False):
        x=dict(label=label,args=args,src=layout(src),before=probe(src,nix),source_sha=hashlib.sha256(src.read_bytes()).hexdigest())
        for tool in tools:
            x[tool.name]=result(tool,args,src,src.parent/('out-'+tool.name+'.so'),nix)
        data.append(x)
        print(label,x['original']['rc'],x['direct']['rc'],x['original'].get('pos',{}).get('base'),x['direct'].get('pos',{}).get('base'),x['original'].get('observed'),x['direct'].get('observed'),flush=True)
    g=work/'gnu'
    for label in ['bound','subscribed','equal-byte']:
        target='$ORIGIN/other' if label=='equal-byte' else '$ORIGIN/new'
        record(label,g/(label+'.so'),['--print-rpath','--set-rpath',target])
    longdir='new-location-with-a-much-longer-ELF-search-path-than-the-original-spelling'
    shutil.copytree(g/'new',g/longdir,dirs_exist_ok=True)
    record('gnu-grow',g/'first.so',['--set-rpath','$ORIGIN/'+longdir])
    record('gnu-add',g/'first.so',['--add-rpath','$ORIGIN/'+longdir])
    n=work/'nix'
    n.mkdir(exist_ok=True)
    original=Path('/nix/store/nw9zbfc171gdsali7fcgl6rayfy5ykkx-zlib-1.3.2/lib/libz.so.1.3.2')
    src=n/'original.so'
    shutil.copyfile(original,src)
    print('nix layout',layout(src),flush=True)
    old=layout(src)['value']
    growing='/unused/long/path/for/a/growing/Nix/library:'+old
    record('nix-grow',src,['--set-rpath',growing],True)
    longer=n/'grown.so'
    run(tools[0],'--set-rpath',growing,'--output',longer,src,check=True)
    record('nix-fit',longer,['--set-rpath',old],True)
    record('nix-shrink',longer,['--shrink-rpath'],True)
    (work/'results.json').write_text(json.dumps(data,indent=2)+'\n')
if __name__=='__main__': main(Path(sys.argv[1]).resolve())
