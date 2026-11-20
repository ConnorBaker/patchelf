"""Exercise the actual source-qualified rehome, standalone remove and version re-election."""
import argparse,hashlib,json,os,struct,subprocess,tempfile
from pathlib import Path
from cover import headers,move_sht,retained_link,wrong_count
def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def shapes(p):
    b=p.read_bytes();sh,s,n=headers(b)
    rows=[struct.unpack_from('<IIQQQQIIQQ',b,sh+s*i) for i in range(n)]
    t,=[r for r in rows if r[1]==0x6ffffffe]
    linked=rows[t[6]]
    ph,=struct.unpack_from('<Q',b,32);stride,count=struct.unpack_from('<HH',b,54)
    pos,size=next((r[2],r[5]) for r in (struct.unpack_from('<IIQQQQQQ',b,ph+stride*i) for i in range(count)) if r[0]==2)
    tags=dict(struct.iter_unpack('<QQ',b[pos:pos+size]))
    return dict(sht=sh,linked_offset=linked[4],linked_size=linked[5],runtime_address=tags[5],runtime_size=tags[10],need_address=tags[0x6ffffffe],need_table=t[4],link=t[6])
def run():
    parser=argparse.ArgumentParser()
    for key in ['lake','mathlib','imports','old','new','reader','original','larger','out']:
        parser.add_argument('--'+key,required=True,type=Path)
    args=parser.parse_args();args.out.mkdir(parents=True,exist_ok=True)
    work=Path(tempfile.mkdtemp(prefix='real GNU versions ',dir=args.out)).resolve()
    env={k:os.environ[k] for k in ['HOME','PATH','LANG','LC_ALL','TMPDIR'] if k in os.environ}
    env['LEAN_PATH']=str(args.imports.resolve())
    lake=args.lake.resolve()
    env['LEAN_PATH']=subprocess.run([lake,'env','printenv','LEAN_PATH'],cwd=args.mathlib,env=env,
        text=True,capture_output=True,check=True).stdout.strip()
    def lean(module,*a,check=True):
        return subprocess.run([lake.with_name('lean'),'--run',module.resolve(),*a],cwd=work,env=env,
            capture_output=True,text=True,timeout=160,check=check)
    def compare(a,b): return lean(args.reader,'compare',a.name,b.name).stdout.strip()
    report={}
    for (name,expected,mid,end,path) in [
        ('original','a471922c','92e89542','e4feaf59',args.original),
        ('larger','5d7becc8','e653b683','59f39e97',args.larger)]:
        src=work/(name+' input');src.write_bytes(path.read_bytes());orig=digest(src)
        assert orig.startswith(expected)
        m=work/(name+' middle');o=work/(name+' removed')
        lean(args.new,src.name,'shared',m.name,o.name)
        assert digest(src)==orig and digest(m).startswith(mid) and digest(o).startswith(end)
        assert compare(src,m)==compare(src,o)=='true'
        assert 'RUNPATH' in subprocess.run(['readelf','-dW',m],capture_output=True,text=True,check=True).stdout
        assert 'RUNPATH' not in subprocess.run(['readelf','-dW',o],capture_output=True,text=True,check=True).stdout
        report[name]={'source':orig,'middle':digest(m),'output':digest(o),'geometry':[shapes(p) for p in (src,m,o)]}
        if name=='original':
            for variant,make in [('relocated-section-table',move_sht),
                                 ('old-linked-pool',lambda middle:retained_link(src.read_bytes(),middle))]:
                t=work/variant;t.write_bytes(make(m.read_bytes()))
                assert compare(m,t)=='true'
                report[variant]={'source':digest(t),'geometry':shapes(t),'paired_read_equal':True}
            bad=work/'sh_info disagrees';bad.write_bytes(wrong_count(src.read_bytes()))
            a=work/'old-count-middle';b=work/'old-count-removed'
            lean(args.old,bad.name,'shared',a.name,b.name)
            sentinel=b'prior destination'
            m1=work/'new-count-middle';m2=work/'new-count-removed'
            m1.write_bytes(sentinel);m2.write_bytes(sentinel)
            failed=lean(args.new,bad.name,'shared',m1.name,m2.name,check=False)
            assert failed.returncode!=0 and 'GNU version count or extent' in failed.stderr and m1.read_bytes()==m2.read_bytes()==sentinel
            report['count-mismatch']={'input':digest(bad),'legacy_middle':digest(a),'legacy_output':digest(b),'new_refusal':'GNU version count or extent','destinations_preserved':True}
    print(json.dumps(report,indent=2))
if __name__=='__main__':run()
