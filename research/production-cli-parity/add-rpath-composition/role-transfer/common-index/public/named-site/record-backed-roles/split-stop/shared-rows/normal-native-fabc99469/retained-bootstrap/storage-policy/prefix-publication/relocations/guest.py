from pathlib import Path
import hashlib, tempfile,subprocess,os,struct,resource
def run_bash(inputs):
    sh=Path('/nix/store/czx7cscpnqqmc9nwmbpnv2zcvck64mmf-bash-5.3p20/bin/bash')
    loader=Path('/nix/store/nhphqkv18x8fpf3flz0bsm1h554pawn7-glibc-2.44-57/lib/ld-linux-aarch64.so.1')
    with tempfile.TemporaryDirectory(prefix='reloc-ld-',dir='/tmp') as t:
        td=Path(t);slot=td/'ld';entry=td/'bash'
        b=bytearray(sh.read_bytes());at=struct.unpack_from('<Q',b,32)[0];unit,num=struct.unpack_from('<HH',b,54)
        ph,=[s for s in range(at,at+unit*num,unit) if struct.unpack_from('<I',b,s)[0]==3]
        offset,size=struct.unpack_from('<Q',b,ph+8)[0],struct.unpack_from('<Q',b,ph+32)[0]
        assert Path(os.fsdecode(bytes(b[offset:offset+size]).split(b'\0')[0])).resolve()==loader.resolve()
        name=os.fsencode(slot)+b'\0';assert len(name)<=size
        b[offset:offset+size]=name.ljust(size,b'\0');entry.write_bytes(b);entry.chmod(0o755)
        result={}
        for label,f in inputs.items():
            slot.write_bytes(f.read_bytes());slot.chmod(0o755)
            args=['--noprofile','--norc','-c','printf "%s\\n" "$BASH_VERSION"; exit 37']
            def check(cmd):
                p=subprocess.run([*cmd,*args],capture_output=True,timeout=10,env={'PATH':'/usr/bin:/bin'},preexec_fn=lambda:resource.setrlimit(resource.RLIMIT_CORE,(0,0)))
                # The RELA addend can change loader debugging. Its stderr varies
                # across launches, so this control enrolls only stdout and exit status.
                stderr = "not enrolled" if label == "flip-3072" else p.stderr.decode()
                return [p.returncode, p.stdout.decode(), stderr]
            result[label]={'file':hashlib.sha256(f.read_bytes()).hexdigest(),'explicit':check([slot,sh]),'kernelPTInterp':check([entry])}
        return {'bash':str(sh),'bashSha256':hashlib.sha256(sh.read_bytes()).hexdigest(),'results':result}
