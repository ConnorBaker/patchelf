from pathlib import Path
import hashlib,subprocess,json,sys,struct
q=Path(sys.argv[1]);exe=Path(sys.argv[2]);cases={}
def digest(b):return hashlib.sha256(b).hexdigest()
def run(p):
 p.chmod(0o755)
 return subprocess.run([p]).returncode
for name in ('complete-terminator','partial-padding','split-padding','both-short','both-spare','unequal-spare','original','records','opaque','callback'):
    files={}
    for end in ('','.normalized','.candidate'):
        p=q/(name+end)
        if not p.exists():continue
        b=p.read_bytes();record={'sha256':digest(b),'extent':struct.unpack_from('<QQ',b,320)}
        if name not in ('records','opaque'):
            code=run(p);assert code==(1 if name=='callback' and end=='' else 2 if name=='callback' else 0)
            record['native_exit']=code
            if end=='.candidate':
                assert subprocess.check_output([exe,'--print-rpath',p])==b'\xff\n'
        if name=='opaque':
            x=subprocess.run(['readelf','--debug-dump=links',p],capture_output=True).stdout.split(b'Contents of the .gnu_debuglink section:')[-1]
            record['debuglink_stdout_hex']=x.hex()
        files[end or 'source']=record
    cases[name]=files
cb=q/'callback.candidate';out=q/'callback.intervention';b=bytearray(cb.read_bytes());struct.pack_into('<Q',b,320,464);out.write_bytes(b)
assert run(out)==1 and subprocess.check_output([exe,'--print-rpath',out])==b'\xff\n'
changed=[i for i,(a,x) in enumerate(zip(cb.read_bytes(),b)) if a!=x];assert changed==[320,321]
cases['intervention']={'source':'callback.candidate','changes':changed,'filesz':464,'memsz':512,'native_exit':1,'sha256':digest(b)}
(q.parent/'native.json').write_text(json.dumps(cases,indent=2)+'\n')
