"""Apply the production command and each design to the same observable requests."""
from pathlib import Path
import ctypes,json,os,shutil,subprocess as sp,struct,sys,hashlib
import examples as ex, cross, retired
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def compare(w,program):
    rows=[]
    def case(label,src,args,read):
        out=src.parent/'cross-result.so';out.write_bytes(b'untouched')
        p=sp.run([w/program,*args,'--output',out,src],capture_output=True)
        obj=dict(label=label,argv=args,source=sha(src),returncode=p.returncode)
        if p.returncode:obj.update(error=p.stderr.decode().strip(),unpublished=out.read_bytes()==b'untouched')
        else:
            try:obj.update(reader=read(out),out=sha(out))
            except Exception as e:obj['failed_reader']=str(e)
        rows.append(obj)
    for row in json.loads((w/'results.json').read_text()):
        k=row['label'];n=k.startswith('nix')
        src=(w/('nix/original.so' if k=='nix-grow' else 'nix/grown.so') if n else w/'gnu'/('first.so' if k.startswith('gnu-') else k+'.so'))
        case(k,src,row['args'],lambda out:dict(process=ex.probe(out,n),path=ex.layout(out)))
    d=w/'cross';source=d/'libclient.so'
    def shared(out):
        ret=sp.check_output([sys.executable,'-c','import ctypes as c,sys; print(c.CDLL(sys.argv[1]).invoke())',out],env=dict(os.environ,LD_LIBRARY_PATH=str(d)))
        return dict(elf=cross.readers(out),process=int(ret))
    for op in [['--set-rpath','$ORIGIN'],['--replace-needed','libold.so','libalternate-provider.so'],['--set-soname','libclient.so']]:
        case('shared-'+op[0],source,op,shared)
    src=w/'alias-input.so';b=bytearray(src.read_bytes());ss=retired.sections(b)[2];sy=next(s for s in ss if s[1]==11);i=retired.symbol_names(src,retired.sections).index('a_symbol_name');st=ss[sy[6]];idx=struct.unpack_from('<Q',b,retired.dynamic(b)[1][15][0])[0];va=st[3]+idx
    for width in [4,14]:
        struct.pack_into('<HQQ',b,sy[4]+sy[9]*i+6,sy[6],va,width);src.write_bytes(b)
        case('detached-'+str(width),src,['--set-rpath','$ORIGIN/much-longer-private-path'],lambda o:retired.probe(o,va))
    (w/(program+'-cases.json')).write_text(json.dumps(rows,indent=2)+'\n')
    print(program,[(r['label'],r['returncode'],r.get('error') or r.get('failed_reader') or 'read') for r in rows])
if __name__=='__main__':compare(Path.cwd(),sys.argv[1])
