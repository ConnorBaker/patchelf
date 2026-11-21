"""Rebuild the linked object-reader proof on the registered stage-model dependencies."""
from pathlib import Path
import argparse, gzip, hashlib, json, os, shutil, struct, subprocess, tempfile

packet=Path(__file__).resolve().parent
fresh=['MappedPath','StageModel','ObjectReads','LocationRead','PayloadPair','AcquiredValues','ObjectGuard']
area='research/production-cli-parity/foreign-official-mips-pages/'
group=area+'osabi-path/nonmips/composed-i386/'
historical=area+'residual-consumers/backing-insertion/source-geometry/field-image/object-forward/'
digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()

def bind(roots,sdk,env):
    rows={}
    def visit(n):
        if n in rows:return
        stem=n.replace('.','/');t=next(r/stem for r in roots if (r/(stem+'.lean')).is_file())
        p=t.with_suffix('.lean');parents={}
        for line in subprocess.check_output([sdk/'lean','--deps',p],cwd=roots[0],env=env,text=True).splitlines():
            u=Path(line)
            r=next((r for r in roots if u.is_relative_to(r)),None)
            if r:
                k='.'.join(u.relative_to(r).with_suffix('').parts);visit(k);parents[k]=digest(u)
        ss=p.read_text().splitlines()
        rows[n]=dict(source=digest(p),artifact=digest(t.with_suffix('.olean')),direct=parents,
                     physical=len(ss),nonblank=sum(bool(k.strip()) for k in ss),
                     facets={q.name[len(t.name):]:digest(q) for q in t.parent.glob(t.name+'.*')
                             if q.name.endswith(('.ir','.olean.private','.olean.server'))})
    visit('ObjectGuard')
    return rows

def main():
    parser=argparse.ArgumentParser()
    for k in ['repo','sdk','model','lib']:parser.add_argument('--'+k,type=Path,required=True)
    a=parser.parse_args();repo,sdk,model,lib=map(Path.resolve,[a.repo,a.sdk,a.model,a.lib])
    def git(commit,path):
        return subprocess.check_output(['git','-C',repo,'show',commit+':'+path])
    with tempfile.TemporaryDirectory(prefix='i386-object-values-') as temp:
        w=Path(temp);roots=[w,model,lib]
        env=dict(os.environ,PATH=str(sdk)+':'+os.environ['PATH'],LEAN_PATH=':'.join(map(str,roots)))
        hist='988bbc67f1e5086d57b48cc484e47b5415b970f3'
        read=git(hist,historical+'ObjectReads.lean').decode().replace('import Tables\n','').replace(
            'import Patchelf.Elf.ClassPathSlot','import Patchelf.Elf.ClassObjects').replace('open Patchelf Elf ClassView Fields','open Patchelf Elf ClassView')
        (w/'ObjectReads.lean').write_text(read)
        old=git(hist,historical+'ObjectMeaning.lean').decode()
        short=old[old.index('def shortZero'):old.index('def Filed')].replace('payload_shortcut','shortcut')
        backed=old[old.index('private theorem backed'):old.index('theorem payload (')]
        template=(packet/'PayloadPair.lean.in').read_text()
        (w/'PayloadPair.lean').write_text(template.replace('-- historical shortZero, payload_shortcut, backed\n',short+backed))
        for name in ('MappedPath','StageModel','ObjectGuard'):
            (w/(name+'.lean')).write_bytes(git('9a3c0d2d03e83e9423e39385e949b8bfb4260812',group+'source-assessment/computed-writer/carried-resources/'+name+'.lean'))
        for name in fresh:
            src=name+'.lean'
            if not (w/src).exists():shutil.copyfile(packet/src,w/src)
            subprocess.run([sdk/'lean','-DwarningAsError=true','-o',name+'.olean',src],env=env,cwd=w,check=True)
        expected=json.loads(gzip.decompress((packet/'bindings.json.gz').read_bytes()))
        assert digest(sdk/'lean')==expected['sdk']
        assert bind(roots,sdk,env)==expected['modules']
        subprocess.run([sdk/'leanchecker','ObjectGuard'],env=env,cwd=w,check=True)
        source=git('2b4b49d3','tests/no-rpath-prebuild/no-rpath-i386')
        (w/'i386').write_bytes(source);assert digest(w/'i386')=='abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70'
        sh=struct.unpack_from('<I',source,32)[0];ss,sn=struct.unpack_from('<HH',source,46)
        for off in (7,8):
            b=bytearray(source);owner=27;p=sh+owner*ss
            struct.pack_into('<IIII',b,p+4,8,2,0x8048000+off,0);struct.pack_into('<I',b,p+20,1)
            for i in range(sn):
                row=struct.unpack_from('<10I',b,sh+i*ss)
                if row[1] in (2,11):
                    for q in range(row[4],row[4]+row[5],16):
                        if struct.unpack_from('<I',b,q+4)[0]==0x80484ac:
                            struct.pack_into('<II',b,q+4,0x8048000+off,1);struct.pack_into('<H',b,q+14,owner)
            (w/f'object{off}').write_bytes(b)
        result=subprocess.check_output([sdk/'lean','-DwarningAsError=true','--run',packet/'Cases.lean','i386','object7','object8'],env=env,cwd=w,text=True)
        assert result==(packet/'cases.log').read_text()
        print('PASS: source and all bound inputs, seven fresh proof modules, kernel, both modes on three originals.')
if __name__=='__main__':main()
