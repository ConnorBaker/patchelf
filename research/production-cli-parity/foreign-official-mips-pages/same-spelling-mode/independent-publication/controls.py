"""Replay literal SET on a versioned MIPS main and an ELF DSO with dynamic relocations."""
import argparse, gzip, hashlib, json, os, stat, struct, subprocess, tempfile
from pathlib import Path

H = lambda b: hashlib.sha256(b).hexdigest()
packet = 'research/production-cli-parity/foreign-official-mips-pages'
def blob(repo, ref, path):
    return subprocess.check_output(['git','-C',repo,'show',ref+':'+path])
def geometry(b):
    shoff, = struct.unpack_from('<I',b,32)
    shnum, = struct.unpack_from('<H',b,48)
    sections = [(shoff+i*40,struct.unpack_from('<10I',b,shoff+i*40)) for i in range(shnum)]
    phoff, = struct.unpack_from('<I',b,28)
    phnum, = struct.unpack_from('<H',b,44)
    segments = [(phoff+i*32,struct.unpack_from('<8I',b,phoff+i*32)) for i in range(phnum)]
    h,dyn = next((p,s) for p,s in sections if s[1]==6)
    pool = sections[dyn[6]][1][4]
    pd = next(s for _,s in segments if s[0]==2)
    load = next(s for _,s in segments if s[0]==1 and s[2]<=pd[2]<s[2]+s[4])
    mapped = load[1]+pd[2]-load[2]
    def path(start):
        for p in range(start,start+dyn[5],8):
            k,i = struct.unpack_from('<II',b,p)
            if k in (15,29):return p,i
            assert k, 'source has no active path'
    return h,dyn,segments,path(dyn[4]),path(mapped),pool
def fixture(original,tag,case,provider):
    b = bytearray(original)
    h,dyn,_,(cell,_),_,_ = geometry(b)
    new = (len(b)+7)//8*8
    b.extend(bytes(new-len(b))+b[dyn[4]:dyn[4]+dyn[5]])
    struct.pack_into('<I',b,h+16,new)
    c = new+cell-dyn[4]
    if not provider:
        b[c:c+16]=b[c+8:c+16]+b[c:c+8]
    _,_,segments,(linked,ix),(mapped,_),pool = geometry(b)
    assert linked != mapped and b[pool+ix:pool+ix+13]==b'/nonexistent\0'
    b[pool+ix:pool+ix+13]=b'$ORIGIN/libs\0'
    struct.pack_into('<I',b,linked,44-tag if case=='linked' else tag)
    struct.pack_into('<II',b,mapped,tag if case in ('match','text','linked') else 44-tag,
                     ix+int(case in ('both','text')))
    if case=='watch':
        p,_=next((p,s) for p,s in segments if s[0]==0)
        struct.pack_into('<8I',b,p,0x6ffea000,mapped,0x400000+mapped,0x400000+mapped,1,1,4,1)
    if case=='cache':
        _,ph=next((p,s) for p,s in segments if s[0]==4)
        note=struct.pack('<III',6,16,0x63a86cb6)+b'NixOS\0\0\0'+bytes(16)
        b[ph[1]:ph[1]+len(note)]=note
    return bytes(b),linked if case=='linked' else mapped

def main(args,d):
    if args.qemu:
        env=dict(os.environ)
        env.pop('LD_LIBRARY_PATH',None)
        env.pop('QEMU_SET_ENV',None)
        (d/'libs').mkdir()
        for lib in ['libfoo','libbar']:
            path=packet+'/version-filename-origin/'+lib+'.gz'
            (d/'libs'/(lib+'.so')).write_bytes(gzip.decompress(blob(args.repo,'471decca',path)))
        def guest(path):
            executable=d/'guest-file'
            executable.write_bytes(path.read_bytes())
            executable.chmod(0o755)
            return subprocess.run([args.qemu,'-L',args.sysroot,executable],env=env,capture_output=True).returncode
    result={}
    tail=d/'tail'; tail.write_bytes(b'$ORIGIN/libs\0Z')
    for provider in (False,True):
        family='provider' if provider else 'main'
        name='provider.elf.prepared' if provider else 'free.elf'
        data=gzip.decompress(blob(args.repo,'c72091d75',packet+'/mode-only/native-799efe3a/fixtures/'+name+'.gz'))
        for tag in (15,29):
            for case in (['mode','linked'] if provider else ['match','mode','linked','text','both','watch','cache','tail']):
                original,cell=fixture(data,tag,case,provider)
                source=d/'src'; source.write_bytes(original)
                args0=(['--force-rpath'] if tag==15 else [])+['--set-rpath','@'+str(tail) if case=='tail' else '$ORIGIN/libs']
                for stage,editor in [('799',args.old),('candidate',args.new)]:
                    dst=d/'dst'; sentinel=b'untouched-publication'
                    dst.write_bytes(sentinel);dst.chmod(0o640)
                    p=subprocess.run([editor,*args0,'--output',dst,source],capture_output=True)
                    final=dst.read_bytes()
                    ok=case=='match' or (stage=='candidate' and case in ('mode','linked'))
                    expected=bytearray(original)
                    if case in ('mode','linked'):expected[cell]=tag
                    assert (p.returncode==0)==ok and final==(expected if ok else sentinel), (family,tag,case,stage,p.stderr)
                    assert source.read_bytes()==original and stat.S_IMODE(dst.stat().st_mode)==0o640
                    row={'source':H(original),'rc':p.returncode,'output':H(final),'changed':[cell] if ok and case in ('mode','linked') else [],'error':p.stderr.decode().strip()}
                    if args.qemu and not provider and case=='mode' and ok:
                        row['guest']=[guest(source),guest(dst)]
                        assert row['guest']==([127,46] if tag==15 else [46,127])
                    result[f'{family}/{tag}/{case}/{stage}']=row
    return result

if __name__=='__main__':
    p=argparse.ArgumentParser()
    for n in ('repo','old','new','report'):p.add_argument('--'+n,required=True,type=Path)
    for n in ('qemu','sysroot'):p.add_argument('--'+n,type=Path)
    args=p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:result=main(args,Path(tmp))
    args.report.write_text(json.dumps(result,indent=2)+'\n')
