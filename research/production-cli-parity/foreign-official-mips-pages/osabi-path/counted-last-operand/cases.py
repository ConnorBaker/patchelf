import argparse,gzip,hashlib,json,os,subprocess,tempfile
from pathlib import Path

def main():
    parser=argparse.ArgumentParser()
    for n in ['repo','lean','lib','ffi','old','upstream','out']: parser.add_argument('--'+n,type=Path,required=True)
    a=parser.parse_args();here=Path(__file__).resolve().parent
    h=lambda x:hashlib.sha256(x).hexdigest()
    fixture='research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/source.gz'
    src=bytearray(gzip.decompress(subprocess.check_output(['git','-C',a.repo,'show','471deccaf2e2c6344b50fc0fc80c771932776da5:'+fixture])))
    assert src[772:780]==bytes(8);src[772:780]=bytes.fromhex('01000000cd000000')
    assert h(src)=='763ef130b7408293dd96622479b4fac534c540668dc34c59627f027b0de9b2ea'
    assert h(a.old.read_bytes())=='f4ac77d06915fd0a60fb9b618e94f57544a995559c51a6d99582b13e342fabdd'
    assert h(a.upstream.read_bytes())=="48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261"
    tool={'391':[a.old],'candidate':[a.lean,'--load-dynlib='+str(a.ffi),'--run',here/'Public.lean'],'upstream':[a.upstream]}
    rows={}
    with tempfile.TemporaryDirectory() as t:
        root=Path(t);(root/'source').write_bytes(src)
        for name,contents in [(b'invalid',b'\xff'),(b'nul',b'gnu\x00'),(b'gnu',b'\x0bGnU\x0c'),(b'\xff',b'GNU'),(b'empty',b'')]:
            open(os.path.join(os.fsencode(root),name),'wb').write(contents)
        cases=[('invalid-lost',[b'@invalid',b'gnu'],3),('invalid-wins',[b'gnu',b'@invalid'],None),('missing-lost',[b'@missing',b'gnu'],'missing'),('missing-wins',[b'gnu',b'@missing'],'missing'),('nul-lost',[b'@nul',b'gnu'],3),('nul-wins',[b'gnu',b'@nul'],None),('empty',[b'@empty'],None),('raw-path',[b'@\xff'],3),('gnu-whitespace',[b'@gnu'],3),('raw-literal-lost',[b'\xff',b'sysv'],0),('raw-literal-wins',[b'gnu',b'\xff'],None),('linux-sysv',[b'linux',b'sysv'],0),('sysv-linux',[b'sysv',b'linux'],3)]
        for n,args,wanted in cases:
            rows[n]={}
            for k,cmd in tool.items():
                dest=root/'out';dest.write_bytes(b'sentinel')
                opts=[z for b in args for z in [b'--set-os-abi',b]]
                v=subprocess.run([*cmd,*opts,'--output','out','source'],cwd=root,env=dict(os.environ,LEAN_PATH=str(a.lib),LC_ALL='C'),capture_output=True)
                data=dest.read_bytes()
                err=v.stderr.decode('utf-8','replace').strip()
                rows[n][k]=dict(status=v.returncode,stderr=err,sha256=h(data),osabi=data[7] if data[:4]==b'\x7fELF' else None)
                if k in ['candidate','upstream']:
                    if isinstance(wanted,int):assert v.returncode==0 and data[7]==wanted,(n,k,rows[n][k])
                    else:assert v.returncode!=0 and data==b'sentinel' and ('missing' if wanted=='missing' else 'unrecognized OS ABI') in err,(n,k,rows[n][k])
            assert rows[n]['candidate']['sha256']==rows[n]['upstream']['sha256'],(n,rows[n])
            assert (root/'source').read_bytes()==src
        for n,flags,inputname in [
            ("grouped-plain",["--set-os-abi","gnu","--set-rpath","."],"source"),
            ("grouped-lost",["--set-os-abi","@invalid","--set-rpath",".","--set-os-abi","gnu"],"source"),
            ("grouped-path-first",["--set-rpath",".","--set-os-abi","@invalid","--set-os-abi","gnu"],"source"),
            ("missing-input",["--set-os-abi","@invalid"],"missing-input"),
            ("print-before-abi",["--print-os-abi","--set-os-abi","@invalid"],"source")]:
            rows[n]={}
            for k,cmd in tool.items():
                dest=root/'out';dest.write_bytes(b'sentinel')
                v=subprocess.run([*cmd,*flags,"--output","out",inputname],cwd=root,env=dict(os.environ,LEAN_PATH=str(a.lib),LC_ALL='C'),capture_output=True)
                err=v.stderr.decode('utf-8','replace').strip(); data=dest.read_bytes()
                rows[n][k]=dict(status=v.returncode,stderr=err,stdout=v.stdout.decode(),sha256=h(data))
                if k in ['candidate','upstream'] and n.startswith("grouped"):
                    assert v.returncode==0 and data[7]==3 and h(data)==rows["grouped-plain"][k]["sha256"],(n,k,err)
                if k in ['candidate','upstream'] and n=="missing-input":
                    assert v.returncode and "missing-input" in err and data==b"sentinel",(n,k,err)
                if k in ['candidate','upstream'] and n=="print-before-abi":
                    assert v.returncode and "unrecognized OS ABI" in err and v.stdout and data==b"sentinel",(n,k,err)
            assert (root/'source').read_bytes()==src
        assert rows['grouped-plain']['candidate']['sha256']==rows['grouped-plain']['391']['sha256']
    a.out.write_text(json.dumps(rows,indent=2)+'\n')
if __name__=='__main__':main()
