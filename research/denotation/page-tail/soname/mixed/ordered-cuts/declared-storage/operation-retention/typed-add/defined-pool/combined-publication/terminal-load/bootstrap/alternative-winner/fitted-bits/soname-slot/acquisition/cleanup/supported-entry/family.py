"""Vary the executed UBFX immediate independently of the source-only predicted writes."""
import hashlib,struct,subprocess,runpy
from pathlib import Path
P=Path(__file__).resolve().parent
def run(env,sdk,w):
    forecast=runpy.run_path(str(P/"source.py"))["predict"]
    result=[]
    for owner in [8,16]:
        original=(w/f"watch-{owner}").read_bytes()
        for bit in range(8):
            n=bytearray(original);struct.pack_into("<I",n,364,0x53000000|(bit<<16)|(bit<<10))
            src=w/f"family-{owner}-{bit}";src.write_bytes(n);src.chmod(0o755)
            original_exit=subprocess.run([src],timeout=5).returncode
            predicted,shift,addr=forecast(n,b"/original/long",True,True)
            out=w/"member";out.write_bytes(b"sentinel")
            p=subprocess.run([sdk/"lean","--run",P/"Command.lean","bit",src,"--force-rpath","--set-rpath","/original/long","--output",out,src],cwd=w,env=env,capture_output=True,text=True)
            assert p.returncode==0 and out.read_bytes()==predicted
            out.chmod(0o755);status=subprocess.run([out],timeout=5).returncode
            assert original_exit==status==((n[addr]>>shift)&1)
            result.append([owner,bit,original_exit,hashlib.sha256(predicted).hexdigest()])
    return result
