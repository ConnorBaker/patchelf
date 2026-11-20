"""Exercise ordinary 9e set-rpath, the native Nix client and the NAR reference scanner."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import struct
import subprocess

ap = argparse.ArgumentParser(description=__doc__)
for k in ('editor', 'scanner', 'out'):
    ap.add_argument('--'+k, type=Path, required=True)
args = ap.parse_args()
editor, scanner, work = (p.resolve() for p in (args.editor, args.scanner, args.out))
work.mkdir(exist_ok=False, parents=True)
here = Path(__file__).resolve().parent
base = here.parent.parent
manifest = json.loads(gzip.decompress((base.parent/'requests.json.gz').read_bytes()))['sources']
expected = {
    'cli': '095569833aedc36ec7618f3d009738fecb8468355f41574f65086b219ab730a4',
    'lib': '65c1a17cbd2b32b83dfa6e5f80db8714164cdad1f3020aec2930dae48835dbe0',
}

def sha(data):
    return hashlib.sha256(data).hexdigest()

assert sha(editor.read_bytes()) == '76c10cf5219a1c637aa82ff7b430f189650d4949c71b882e60269f628d86167e'
assert sha(scanner.read_bytes()) == '059d1ed350b1cbd9ac494d9528ad6c9be05c223a1f1b1f73fdf6a3430f6a338e'

def dynamic(data):
    phoff, = struct.unpack_from('<Q', data, 32)
    width, count = struct.unpack_from('<HH', data, 54)
    ph = [struct.unpack_from('<II6Q', data, phoff+i*width) for i in range(count)]
    seg, = [s for s in ph if s[0] == 2]
    rows = []
    for tag, value in struct.iter_unpack('<QQ', data[seg[2]:seg[2]+seg[5]]):
        if not tag: break
        rows.append((tag,value))
    def one(t):
        x, = [v for k,v in rows if k == t]
        return x
    va, length, ix = one(5), one(10), one(29)
    load, = [s for s in ph if s[0] == 1 and s[3] <= va and va+length <= s[3]+s[5]]
    pos = load[2]+va-load[3]
    raw = data[pos:pos+length]
    def name(i):
        return raw[i:raw.index(0,i)]
    return pos,length,ix,name(ix),[name(i) for t,i in rows if t==1]

def invoke(argv, **kw):
    return subprocess.run(argv, capture_output=True, timeout=180, check=True, **kw)

def membership(file, provider):
    out = invoke([scanner,file,provider]).stdout.decode().splitlines()
    assert out in ([],[provider])
    return provider in out

report = {'product':'9e5495de182db9f7df58538016358a496d88cf9d', 'editor':sha(editor.read_bytes()),
          'scanner':sha(scanner.read_bytes()), 'cases':[]}
for key, source in manifest.items():
    src, provider = Path(source['path']), Path(source['provider'])
    basename = provider.parts[3]
    ref = basename[:32].encode()
    original = src.read_bytes()
    assert sha(original)==source['sha256']
    pos,length,ix,old,deps = dynamic(original)
    new = (base/'fit-mapped-names/controls'/(key+'.request')).read_bytes()
    assert len(new)<len(old) and new not in old and ref not in new
    slot = pos+ix
    model = bytearray(original)
    model[slot:slot+len(old)] = b'X'*len(old)
    model[slot:slot+len(new)+1] = new+b'\0'
    directory = Path(key+' published with spaces')
    folder = work/directory
    (folder/'providers').mkdir(parents=True)
    (folder/'providers'/provider.name).symlink_to(provider)
    dst = directory/src.name
    output = work/dst
    output.write_bytes(b'preexisting executable destination\n')
    output.chmod(0o755)
    flagv = [b'--set-rpath',new,b'--output',os.fsencode(dst),os.fsencode(src)]
    edited = invoke([os.fsencode(editor),*flagv],cwd=work)
    assert edited.stdout == edited.stderr == b''
    data = output.read_bytes()
    assert data == model and sha(data)==expected[key] and sha(src.read_bytes())==source['sha256']
    assert dynamic(data)==(pos,length,ix,new,deps)
    assert invoke([editor,'--print-rpath',dst],cwd=work).stdout == new+b'\n'
    env = {k:v for k,v in os.environ.items() if k not in
           ('LD_LIBRARY_PATH','LD_PRELOAD','LD_AUDIT','NIX_CONFIG','NIX_REMOTE','NIX_PATH','NIX_USER_CONF_FILES','NIX_CONF_DIR')}
    env.update(HOME=str(folder),XDG_CACHE_HOME=str(folder/'cache'),XDG_STATE_HOME=str(folder/'state'),
               NIX_USER_CONF_FILES='/dev/null',NIX_CONF_DIR=str(folder/'no-conf'),LD_DEBUG='libs')
    exe = "./"+output.name
    if key == 'lib':
        exe = Path(manifest['cli']['path'])
        env['LD_PRELOAD'] = './'+output.name
    client = [exe,'--extra-experimental-features','nix-command','--offline','--store','dummy://','store','info','--json']
    app=invoke(client,cwd=folder,env=env)
    initialized=[x.strip() for x in re.findall(r'calling init: ([^\n]+)',app.stderr.decode(errors='replace'))]
    located=[(folder/x).absolute() for x in initialized]
    def same(p,q):
        return p.exists() and p.samefile(q)
    assert any(same(s,folder/'providers'/provider.name) and 'providers' in s.parts for s in located)
    if key == 'lib': assert any(same(s,output) for s in located)
    assert json.loads(app.stdout) == {'trusted':True,'url':'dummy://'}
    oldRef,newRef=membership(src,basename),membership(output,basename)
    assert oldRef and not newRef and original.count(ref)==1 and data.count(ref)==0
    report['cases'].append(dict(target=key,argv=[os.fsdecode(x) for x in flagv],source=sha(original),
        request=sha(new),output=sha(data),model=sha(model),sourceSize=len(original),outputSize=len(data),
        editedExit=edited.returncode,printedExact=True,poolFileOffset=pos,poolSize=length,index=ix,oldBytes=len(old),
        newBytes=len(new),changedBytes=sum(x!=y for x,y in zip(original,data)),needed=[v.decode() for v in deps],
        guestArgv=[os.fspath(x) for x in client],
        guestCwd=str(directory),preload=env.get('LD_PRELOAD'),actualOutputInitialized=key=='lib',
        viaOrigin=True,guestExit=app.returncode,guestStdout=app.stdout.decode().strip(),
        provider=str(provider),obsoleteStoreReference=basename,originalRef=oldRef,emittedRef=newRef,
        originalHashOccurrences=original.count(ref),emittedHashOccurrences=data.count(ref)))
(work/'receipt.json').write_text(json.dumps(report,indent=2)+'\n')
