from pathlib import Path
import os,sys,hashlib,subprocess,struct,tarfile,json
out=Path(sys.argv[1]).resolve();out.mkdir()
binary, archive, lean, prod = map(lambda a:Path(a).resolve(),sys.argv[2:])
selected = '136f2c8e461b22a8275034195a53af0cce08396a'
assert subprocess.check_output(['git','-C',prod,'rev-parse','HEAD'],text=True).strip()==selected
subprocess.run(['git','-C',prod,'diff','--quiet','HEAD','--','lean'],check=True)
assert 'f72c35b3f637' in subprocess.check_output([lean,'--version'],text=True)
with tarfile.open(archive) as t: src=t.extractfile('operative').read()
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(src)=='7bf3b27d2a055e11924bfaa19464ce1e25d27a96c094db690d151e8463b2e38d'
def named(data):
    b=bytearray(data); sht=struct.unpack_from('<I',b,32)[0]; ents,n,si=struct.unpack_from('<HHH',b,46); pos=sht+ents*si
    off,size=struct.unpack_from('<II',b,pos+16)
    table=b[off:off+size];strings=table+b'.note.nixos.ldcache\0'
    struct.pack_into('<II',b,pos+16,len(b),len(strings));b+=strings
    iname=next(j for j in range(n) if table[struct.unpack_from('<I',b,sht+ents*j)[0]:].split(b'\0',1)[0]==b'.text')
    struct.pack_into('<I',b,sht+ents*iname,size);return b
def broken(data):
    b=bytearray(data);assert struct.unpack_from('<I',b,0x6fd4)[0]==0x6ffffff0
    struct.pack_into('<I',b,0x6fd8,0xfffffff0)
    return b
def mapped(data):
    b=bytearray(data);ph=struct.unpack_from('<I',b,28)[0]; ents,count=struct.unpack_from('<HH',b,42)
    assert count==10 and struct.unpack_from('<I',b,ph+9*ents)[0]==0x6474e552
    struct.pack_into('<II',b,ph+2*ents+16,0x200,0x200)
    struct.pack_into('<8I',b,ph+9*ents,4,0x1d4,0x1d4,0x1d4,24,24,4,4)
    assert b[0x1d4:0x1ec]==bytes(24)
    b[0x1d4:0x1ec]=struct.pack('<3I',6,4,0x63a86cb6)+b'NixOS'+bytes(3)+b'ABCD'
    return b
sources={'mapped':mapped(src),'ordinary':src,'cached':named(src),'malformed':broken(src),'both':broken(named(src)),'short':b'\x7fELF\x01\x01'}
for k,v in sources.items():(out/k).write_bytes(v)
env=dict(os.environ,LEAN_PATH=str(prod/'lean/.lake/build/lib/lean')+':'+str(prod/'lean/.lake/packages/Cli/.lake/build/lib/lean'))
proc=subprocess.run([lean,'-DwarningAsError=true','--run',Path(__file__).with_name('Cases.lean').resolve(),*sources],env=env,cwd=out,check=True,capture_output=True,text=True)
(out/'probe.txt').write_text(proc.stdout)
rows=[]
for name,data in sources.items():
 for request,flags in {'print-only':['--print-needed'],'empty-replacement-list':['--remove-needed','not-present'],
                       'change':['--replace-needed','libchoice.so','other.so'],'identity':['--replace-needed','libchoice.so','libchoice.so'],
                       'absent':['--replace-needed','not-present','other.so'],'empty-name':['--replace-needed','libchoice.so','']}.items():
    target=out/'publication';sentinel=b'existing destination';target.write_bytes(sentinel)
    p=subprocess.run([binary,*flags,'--output','publication',name],cwd=out,capture_output=True)
    assert (out/name).read_bytes()==data
    result=target.read_bytes()
    rows.append([name,request,p.returncode,p.stdout.decode(),p.stderr.decode(), 'sentinel' if result==sentinel else 'source' if result==data else sha(result)])
(out/'receipt.json').write_text(json.dumps({'binary':sha(binary.read_bytes()),'sources':{n:sha(v) for n,v in sources.items()},'cases':rows,'stages':proc.stdout.splitlines()},indent=2)+'\n')
expected=json.loads(Path(__file__).with_name('receipt.json').read_text())
actual=json.loads((out/'receipt.json').read_text())
for key in ['sources','cases','stages']:
    assert actual[key]==expected[key], key
print("PASS: 36 native commands, 36 publication pairs and six source-stage observations")
