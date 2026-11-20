"""Exercise source qualification, real writers, the shared reader and watch lifetime."""
import argparse,ast,hashlib,json,os,struct,subprocess,sys,tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'runtime-symbol-runpath-choice-independent'))
sys.path.insert(0,str(here.parent/'runtime-runpath-choice-independent'))
from fixtures import elected,sections
from elf_refs import decode
p=argparse.ArgumentParser()
for n in ('lake','imports','mathlib','source','symbol_source','bundle','out'):
    p.add_argument('--'+n.replace('_','-'),dest=n,type=Path,required=True)
a=p.parse_args();work=Path(tempfile.mkdtemp(prefix='three placements ',dir=a.out.resolve()))
env={k:v for k,v in os.environ.items() if k in ('PATH','HOME','LANG','LC_ALL','TMPDIR')}
lake=a.lake.resolve();env['LEAN_PATH']=str(a.imports.resolve())
env['LEAN_PATH']=subprocess.check_output([lake,'env','printenv','LEAN_PATH'],cwd=a.mathlib.resolve(),env=env,text=True).strip()
sha=lambda b:hashlib.sha256(b).hexdigest()
def run(main,*argv):
    r=subprocess.run([lake.with_name('lean'),'-DwarningAsError=true','--run',main,*argv],cwd=work,env=env,capture_output=True,text=True,timeout=180)
    assert 'warning:' not in r.stdout+r.stderr
    return r
def ok(main,*argv):
    r=run(main,*argv);assert r.returncode==0,r.stderr;return r.stdout.strip()
writer=a.source.resolve()/'RehomeChoiceMain.lean';reader=a.symbol_source.resolve()/'SymbolRunpathMain.lean'
remove=a.bundle.resolve()/'sources/TypedRunInsertion.lean'
def observed(file):
    vals=ast.literal_eval(ok(reader,'read',file).replace('true','True').replace('false','False'))
    data=(work/file).read_bytes(); rows,refs=decode(data)
    names=elected(data);got=[[[t,bytes(v).hex()] for t,v in l] for l in vals[:2]]+[[bytes(v).hex() if b else None for b,v in vals[2]]]
    assert got==[[r for r in refs if r[0] in (15,29)],[r for r in refs if r[0] not in (15,29)],names]
    return got
def progs(data):
    p=struct.unpack_from('<Q',data,32)[0];w,n=struct.unpack_from('<HH',data,54)
    return [struct.unpack_from('<IIQQQQQQ',data,p+w*i) for i in range(n)]
def watchbytes(data,addr,size):
    row,=[s for _,s in sections(data) if s[1]==1 and s[2]&2 and s[3]==addr and s[5]==size]
    load,=[p for p in progs(data) if p[0]==1 and p[3]<=addr and addr+size<=p[3]+p[5]]
    off=load[2]+addr-load[3]; assert off==row[4]
    return data[off:off+size]
reasons={'original-no-spare':None,'threshold-fail':'RELRO budget','occupied':'source placement',
         'watch-is-got':'mapped retained windows','bad-pool-declaration':'source alignment'}
cases={}
for name,reason in reasons.items():
    data=(a.bundle/(name+'.elf')).read_bytes();file=name+' fixture.elf';(work/file).write_bytes(data)
    dy,=[p for p in progs(data) if p[0]==2];bs,=[s for _,s in sections(data) if s[1]==6]
    rows,_=decode(data);geometry=[len(rows),dy[5]//16,bs[5]//16]
    assert geometry==[25,26,26]
    for text in (['xxxxxxxx','shared'] if reason is None else ['xxxxxxxx']):
        answer=ok(here/'ProbeQualification.lean',text,file).split('\t')
        assert len(answer)==3 and answer[0]==file and answer[2]=='unavailable by construction'
        if reason: assert answer[1]=='error '+reason
        else: assert answer[1]=='ok watch=130944/64'
        rec=dict(source_sha256=sha(data),request=text,capacity=geometry,qualifier=answer[1],fallback_disabled=answer[2])
        dest=name+' '+text+' target.elf';sentinel=b'unchanged';(work/dest).write_bytes(sentinel)
        built=run(writer,file,dest,text)
        if reason:
            assert built.returncode!=0 and built.stderr.strip().endswith(reason) and (work/dest).read_bytes()==sentinel
            rec['refusal']=built.stderr.strip()
        else:
            assert built.returncode==0 and built.stdout.strip()=='rehome watch=130944/64'
            new=(work/dest).read_bytes();oldobs=observed(file);newobs=observed(dest)
            assert newobs==[[[29,text.encode().hex()]],oldobs[1],oldobs[2]]
            assert watchbytes(data,130944,64)==watchbytes(new,130944,64)
            raw_old=decode(data)[1]; raw_new=decode(new)[1];assert raw_new==[[29,text.encode().hex()]]+raw_old
            rec.update(output_sha256=sha(new),old=oldobs,new=newobs,raw_order=raw_new,watch_sha256=sha(watchbytes(new,130944,64)))
            for policy in ['stored','fresh']:
                absent=policy+' '+text+'.elf'
                refused=run(reader,policy,file,absent,text)
                assert refused.returncode!=0 and not (work/absent).exists()
                rec['refused_'+policy]=refused.stderr.strip()
            dst=text+' separate removal.elf';bad=run(remove,dest,dst,'remove',text)
            assert bad.returncode!=0 and 'unique adjacent allocated PROGBITS watch required' in bad.stderr and not (work/dst).exists()
            rec['remove_with_new_watch']=bad.stderr.strip()
            dst=text+' roundtrip.elf';ok(remove,file,dst,'roundtrip',text)
            assert observed(dst)==oldobs
            rec['roundtrip_sha256']=sha((work/dst).read_bytes())
            rec['roundtrip_restored_bytes']=(work/dst).read_bytes()==data
        assert (work/file).read_bytes()==data;cases[name+' '+text]=rec;print(name,text,flush=True)
report=work/'review.json';report.write_text(json.dumps(cases,indent=2)+'\n');print(report)
