from pathlib import Path
import hashlib,os,struct,subprocess as sp,json
def run(d,l):
    env={'LEAN_PATH':str(d/'checked'),'PATH':os.defpath,'LC_ALL':'C'};out={}
    orig=(d/'original').read_bytes();ph,sh=struct.unpack_from('<QQ',orig,32);p=ph+5*56
    for name,shift,partial,invalid,duplicate in [
      ('bad-alias-partial',22,True,False,False),('bad-alias-owner',22,False,True,False),
      ('equal-partial',21,True,False,False),('equal-owner-type',21,False,True,False),
      ('equal-repeat',21,False,False,True),('real-symbol-duplicate',21,False,False,False),('unequal-plus-invalid-real-owner',22,False,False,False),('bad-repeat-partial',22,True,False,True)]:
        b=bytearray(orig)
        struct.pack_into('<II6Q',b,p,1,4,0,0x60000,0,0,0,1)
        b[p+shift+4]=1 if invalid else 3
        struct.pack_into('<HQQ',b,p+shift+6,5,0x848,0)
        for i in ([4,20] if duplicate else [4]):
            h=sh+i*64;struct.pack_into('<I',b,h+4,11);struct.pack_into('<QQ',b,h+24,p+shift,25 if partial else 24)
            struct.pack_into('<IIQQ',b,h+40,5,0,1,24)
        if name in ('real-symbol-duplicate','unequal-plus-invalid-real-owner'):
            count=struct.unpack_from('<H',b,60)[0]
            symsect,=[sh+64*i for i in range(count) if struct.unpack_from('<I',b,sh+64*i+4)[0]==2]
            off=struct.unpack_from('<Q',b,symsect+24)[0]
            # Reassign one real local symbol record, alongside the aliased section owner.
            struct.pack_into('<IBBHQQ',b,off+24,0,3 if name=='real-symbol-duplicate' else 1,0,5,0x848,0)
        f=d/'tests'/name;f.write_bytes(b);f.chmod(0o750);observed=[]
        for cmd in [[d/'prior'],[l,'--run',Path((d/'q').read_text().strip()).parent/'Run.lean']]:
            dest=d/'tests'/'error-out';dest.write_bytes(b'sentinel');dest.chmod(0o750);t=dest.stat()
            c=sp.run([*cmd,'--add-rpath','$ORIGIN/../lib','--output',dest,f],env=env,capture_output=True,timeout=40)
            observed.append([c.returncode,c.stderr.decode().strip(),hashlib.sha256(dest.read_bytes()).hexdigest(),
                t.st_mode==dest.stat().st_mode and t.st_mtime_ns==dest.stat().st_mtime_ns])
        assert observed[0]==observed[1],(name,observed)
        out[name]=observed[0]
    return out
if __name__=='__main__':
 d=Path.cwd();print(json.dumps(run(d,Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin/lean'),indent=2))
