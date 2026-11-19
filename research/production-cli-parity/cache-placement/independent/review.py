from pathlib import Path
import hashlib,json,os,struct,subprocess,tempfile
here=Path(__file__).resolve().parent
import argparse
cli=argparse.ArgumentParser()
for flag in ('source','candidate','reference-output','libs','observer','report-dir'):
    cli.add_argument('--'+flag,required=True,type=Path)
options=cli.parse_args()
binary=options.candidate.resolve()
original=options.source.resolve()
sha=lambda b: hashlib.sha256(b).hexdigest()
assert sha(original.read_bytes()) == 'c533caae11af46785fab6108204f54203ce85a8a40f30b8ec5fb06840f2a1d5f'
assert sha(binary.read_bytes())=='64706bda613f7d6d8e184f9de955469b10ca7e4f9624303931648111c5c2a27b'
fresh=Path(tempfile.mkdtemp(dir=options.report_dir,prefix='cases-'))
subprocess.run(['cc','-O2','-Wall','-Wextra','-Werror','-shared','-fPIC',here/'cache-note.c','-o',fresh/'cache-note.so'],check=True)
class Image:
    def __init__(self, raw):
        self.raw=raw
        assert raw[:6]==b'\x7fELF\x02\x01'
        h=struct.unpack_from('<HHIQQQIHHHHHH',raw,16)
        self.phoff,self.shoff=h[4:6]; self.shi=h[-1]
        self.ph=[struct.unpack_from('<II6Q',raw,self.phoff+56*i) for i in range(h[9])]
        self.sh=[struct.unpack_from('<IIQQQQIIQQ',raw,self.shoff+64*i) for i in range(h[11])]
        ns=self.sh[self.shi]
        self.strings=raw[ns[4]:ns[4]+ns[5]]
        self.names=[self.strings[s[0]:self.strings.index(0,s[0])].decode() for s in self.sh]
    def note(self):
        r=self.sh[self.names.index('.note.nixos.ldcache')]
        return self.raw[r[4]:r[4]+r[5]]
expected=Image(options.reference_output.read_bytes()).note()
def project(im,addr,page):
    contributions=[]
    for k,f,o,v,p,s,m,a in im.ph:
        if k!=1:continue
        if v//page*page<=addr<(v+m+page-1)//page*page:
            contributions.append((f,o//page*page+addr-v//page*page))
    return contributions
def run(label,size=None,mut=None):
    old=original.read_bytes()
    image=Image(old)
    if mut:
        raw=bytearray(old)
        if mut=='occupied':raw[0xae8]=0x5a
        if mut=='zero-section':
            row=image.names.index('.comment')
            struct.pack_into('<QQ',raw,image.shoff+64*row+24,0xae8,1)
        old=bytes(raw);image=Image(old)
    src=fresh/(label+'.in');src.write_bytes(old);src.chmod(0o755)
    dst=fresh/(label+'.out');args=[str(binary)]
    if size:args+=['--page-size',str(size)]
    args+=['--build-resolution-cache','--output',str(dst),str(src)]
    cmd=subprocess.run(args,capture_output=True)
    assert cmd.returncode==0,(args,cmd.stderr)
    assert src.read_bytes()==old
    out=Image(dst.read_bytes())
    assert out.note()==expected
    assert len(out.ph)==len(image.ph)+2 and len(out.sh)==len(image.sh)+1
    assert out.names[:-1]==image.names
    for i,(x,y) in enumerate(zip(image.sh,out.sh)):
        if i==image.shi:
            assert out.strings.startswith(image.strings)
        else:
            assert x==y
            if x[1] not in (0,8):assert image.raw[x[4]:x[4]+x[5]]==out.raw[x[4]:x[4]+x[5]]
    pages={}
    addr=next(r[3] for r in out.ph if r[0]==6)
    note=out.sh[-1]
    for page in (4096,16384,65536):
        for ph in out.ph:
            if ph[0]==1:assert ph[2]%page==ph[3]%page
        table=project(out,addr,page)
        noteLoad=project(out,note[3],page)
        if not mut:
            assert table==[(5,out.phoff)] and noteLoad==[(4,note[4])]
            for i in range(56 * len(out.ph)):
                assert project(out, addr+i, page) == [(5, out.phoff+i)]
            for i in range(note[5]):
                assert project(out, note[3]+i, page) == [(4, note[4]+i)]
            for x,y in zip(image.ph,out.ph):
                if x[0]==1:
                    assert x[:5]==y[:5] and x[-1]==y[-1]
                    assert x[6]-x[5]==y[6]-y[5] and (x[3]+x[6]+page-1)//page==(y[3]+y[6]+page-1)//page
                elif x[0] != 6:
                    assert x == y
                    assert image.raw[x[2]:x[2]+x[5]] == out.raw[y[2]:y[2]+y[5]]
            assert project(image,note[3],page)==[]
        pages[page]=dict(table=table,note=noteLoad)
    if mut: assert out.phoff>=len(old) and out.raw[0xae8]==old[0xae8]
    else: assert out.phoff==0xae8 and len(out.raw)<200000
    env=dict(os.environ,LD_LIBRARY_PATH=str(options.libs.resolve()),LD_PRELOAD=str(fresh/'cache-note.so')+':'+str(options.observer.resolve()))
    dst.chmod(dst.stat().st_mode|0o111)
    live=subprocess.run([dst],env=env,capture_output=True)
    assert live.returncode==46,(label,live.stderr)
    assert b'Result is 46' in live.stdout and b'zeros=16777216' in live.stderr and b'memory=r--p' in live.stderr
    return dict(label=label,request=size,args=args,source=sha(old),output=sha(out.raw),output_size=len(out.raw),phoff=out.phoff,
                note=sha(out.note()),pages=pages,live=live.stderr.decode(),stdout=live.stdout.decode(),native_status=live.returncode)
reports=[run('default'),run('page4k',4096),run('page16k',16384),run('page64k',65536),run('nonzero',mut='occupied'),run('section',mut='zero-section')]
(fresh/'results.json').write_text(json.dumps(reports,indent=2)+'\n')
print(fresh)
