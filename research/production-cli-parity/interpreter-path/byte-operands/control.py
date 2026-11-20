import argparse,hashlib,json,os,shutil,struct,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for arg in ('source','editor','loader','out'):
    p.add_argument('--'+arg,type=Path,required=True)
a=p.parse_args();a.out.mkdir();d=os.fsencode(a.out.resolve())
for name in [b'ld-\xff',b'ld-\xef\xbf\xbd',b'ld-\xfe',b'ld-newline\n']:
    shutil.copyfile(a.loader,d+b'/'+name);os.chmod(d+b'/'+name,0o755)
def command(args):
    try:
        r=subprocess.run(args,cwd=d,capture_output=True);return dict(rc=r.returncode,stdout=r.stdout.hex(),stderr=r.stderr.hex())
    except OSError as e:return dict(errno=e.errno)
def observe(img):
    ph=struct.unpack_from('<Q',img,32)[0];num=struct.unpack_from('<H',img,56)[0]
    i=next(p for p in range(ph,ph+56*num,56) if struct.unpack_from('<I',img,p)[0]==3)
    off,size=struct.unpack_from('<Q',img,i+8)[0],struct.unpack_from('<Q',img,i+32)[0]
    body=img[off:off+size];return [body.hex(),body.split(b'\0')[0].hex(),body.endswith(b'\0')]
exe=os.fsencode(a.editor.resolve());src=os.fsencode(a.source.resolve())
raw=b'./ld-\xff'; good=b'./ld-\xef\xbf\xbd'
cases=[('raw',[b'--set-interpreter',raw]),('genuine',[b'--set-interpreter',good]),('other',[b'--interpreter',b'./ld-\xfe']),
       ('last',[b'--set-interpreter',good,b'--set-interpreter',raw]),('print-old',[b'--print-interpreter',b'--set-interpreter',raw]),
       ('compound',[b'--set-rpath',b'$ORIGIN',b'--set-interpreter',raw])]
for name,payload in [('response',raw),('genuine-response',good),('embedded',raw+b'\0tail\xfe'),('newline',b'./ld-newline\n'),('empty',b''),('leading-nul',b'\0opaque')]:
    path=b'args-'+name.encode();open(d+b'/'+path,'wb').write(payload);cases.append((name,[b'--set-interpreter',b'@'+path]))
for fn,data in [(b'file\xff',raw),(b'file\xef\xbf\xbd',good)]:
    open(d+b'/'+fn,'wb').write(data)
cases.append(('nonutf-response-name',[b'--set-interpreter',b'@file\xff']))
rows={}
for tag,args in cases:
    dst=d+b'/out-'+tag.encode()
    res=command([exe,*args,b'--output',dst,src])
    if not res['rc']:
        os.chmod(dst,0o755);img=open(dst,'rb').read()
        res.update(kernel=observe(img),printed=command([exe,b'--print-interpreter',dst]),loaded=command([dst]))
    rows[tag]=res
print(json.dumps(dict(source=hashlib.sha256(open(src,'rb').read()).hexdigest(),editor=hashlib.sha256(open(exe,'rb').read()).hexdigest(),results=rows),indent=2))
