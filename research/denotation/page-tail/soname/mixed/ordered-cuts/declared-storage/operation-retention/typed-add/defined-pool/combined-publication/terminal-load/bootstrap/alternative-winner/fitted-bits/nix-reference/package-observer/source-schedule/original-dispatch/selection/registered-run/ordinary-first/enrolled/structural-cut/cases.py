from pathlib import Path
import hashlib,json,os,subprocess,sys
def execute(go,files,work,installed):
    bench={}; outputs={}
    table=[('prefix','prefix.so','A'*96,'bare'),('glibc','prefix-glibc.so','A'*96,'bare'),
      ('two','pkg/main.so','sampled','bare'),('two-keep','pkg/main.so','sampled','keep'),
      ('missing','pkg/main.so','not-stored-anywhere','keep'),('libz',str(installed),'$ORIGIN/new','bare')]
    for name,f,text,mode in table:
        f=files/f; out=work/name; count=3 if name in ('prefix','libz') else 0
        r=subprocess.run([go,'lean','--run','Compare.lean',f,out,text,mode,str(count)],capture_output=True,text=True,check=True)
        lines=r.stdout.splitlines();assert lines[0] in ['original=true','original=false']; k=[l.split() for l in lines[1:]]
        assert len({(s[1],s[3]) for s in k})==1
        bench[name]={str(fast):[int(ns) for test,_,ns,_ in k[2:] if test==fast] for fast in ['true','false']} if count else {}
        outputs[name]={'original':hashlib.sha256(f.read_bytes()).hexdigest(),'qualified':lines[0].endswith('=true'),
            'status':int(k[0][1]),'dest':hashlib.sha256(out.read_bytes()).hexdigest(),'size':int(k[0][3]),'diagnostics':r.stderr.strip().splitlines()[:1]}
    return outputs,bench
if __name__=='__main__':
    w=Path(sys.argv[1]);data,bench=execute(w/'go',w/'files',w/'outputs',Path(sys.argv[2]));(w/'matches.json').write_text(json.dumps(data,indent=2)+'\n');(w/'times.json').write_text(json.dumps(bench,indent=2)+'\n')

def routes(go,files,work,installed):
    records={}
    for name,f,text,mode in [('prefix','prefix.so','A'*96,'bare'),('reference','prefix-glibc.so','A'*96,'bare'),
                             ('two','pkg/main.so','sampled','bare'),('two-keep','pkg/main.so','sampled','keep'),
                             ('installed',str(installed),'$ORIGIN/new','bare')]:
        src=files/f;dest=work/('route-'+name)
        got=subprocess.run([go,'lean','--run','Winner.lean',src,dest,text,mode],check=True,text=True,capture_output=True)
        files_out={ext:hashlib.sha256(Path(str(dest)+ext).read_bytes()).hexdigest() for ext in [
            '', '.preferred','.class','.body','.moved','.reback'] if Path(str(dest)+ext).is_file()}
        records[name]={'input':hashlib.sha256(src.read_bytes()).hexdigest(),'keep':mode,'stdout':got.stdout.splitlines(),
                       'stderr':got.stderr.strip(),'outputs':files_out}
    return records
