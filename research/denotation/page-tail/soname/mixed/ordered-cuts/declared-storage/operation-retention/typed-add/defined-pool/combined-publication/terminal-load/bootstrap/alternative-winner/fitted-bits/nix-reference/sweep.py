import json,subprocess,sys
from pathlib import Path
w=Path(sys.argv[1]);g=json.loads((w/'geometry.json').read_text())['last31']
key=Path(g['old']).parts[3];base=(w/'last31-mask255').read_bytes()
off=g['file'];assert base[off:off+32]==key[:32].encode() and off//4096==(off+31)//4096
tmp=w/'variant.so';found=[];accepted=[]
for i in range(256):
    b=bytearray(base);b[off]=i;tmp.write_bytes(b)
    scan=subprocess.check_output([w/'scan',tmp,key],text=True).strip()
    bit=subprocess.run([w/'client',tmp,g['export'],str(g['va']),'8',key[1:32]],text=True,capture_output=True)
    assert bit.stdout.strip()==f'42 {i&8} 8' and bit.returncode==(0 if i&8==0 else 6)
    assert scan==(key if i==115 else '')
    if scan:found.append(i)
    if bit.returncode==0 and not scan:accepted.append(i)
tmp.unlink()
(w/'sweep.json').write_text(json.dumps({'recognized':found,'bitAndCleanup':accepted,'assignments':256,'unchangedLinkedNameAt':g['sym'],'hashAt':off},indent=2)+'\n')
