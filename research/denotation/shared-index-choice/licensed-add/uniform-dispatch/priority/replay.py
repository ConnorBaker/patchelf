"""Rebuild the compared exact normal/proof roots and check the competing emitted files."""
import argparse
import concurrent.futures
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess as sp
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
import prefix
from shadow import shadow
parent=runpy.run_path(str(HERE.parent/'replay.py'))
sha=lambda b:hashlib.sha256(b).hexdigest()
load=lambda f:json.loads(gzip.decompress(f.read_bytes()))
records=load(HERE/'bindings.json.gz')


def assemble(dst,product,proof):
    g=load(HERE.parent.parent/'bindings.json.gz')['graph'] | load(HERE.parent/'reverse.json.gz')['reverse'] | load(HERE.parent/'prefix-bindings.json.gz')['trial']
    for k,row in g.items():
        n=Path(*k.split('.'))
        for ext,h in {'.lean':row['source'],**row['facets']}.items():
            rel=n.with_suffix(ext)
            src=next(f for t in (proof,product) if (f:=t/rel).is_file())
            data=src.read_bytes()
            assert sha(data)==h,(k,ext)
            dstfile=dst/rel
            dstfile.parent.mkdir(parents=True,exist_ok=True)
            dstfile.write_bytes(data)
    return g


def rebuild(t,g,sdk,stage,patches):
    osenv=os.environ|{'LEAN_PATH':str(t),'PATH':str(sdk)+os.pathsep+os.environ['PATH']}
    for patch,level in patches:
        sp.run(['patch','-s',level,'-i',HERE/patch],cwd=t,check=True)
    table=g|records[stage]['changes']
    reverse={k for k in g if g[k]['source']!=table[k]['source']}
    while (fresh:=reverse|{k for k in g if reverse.intersection(g[k]['direct'])})!=reverse:
        reverse=fresh
    def build(k):
        rel=Path(*k.split('.'));row=table[k]
        sp.run([sdk/'lean','-DwarningAsError=true','-j1','-o',rel.with_suffix('.olean'),rel.with_suffix('.lean')],cwd=t,env=osenv,check=True)
        for ext,h in {'.lean':row['source'],**row['facets']}.items():
            assert sha((t/rel.with_suffix(ext)).read_bytes())==h,(stage,k,ext)
    with concurrent.futures.ThreadPoolExecutor(4) as workers:
        while reverse:
            ready=sorted(k for k in reverse if not reverse.intersection(table[k]['direct']))
            assert ready
            list(workers.map(build,ready));reverse.difference_update(ready)
    for root in ('FileResult','PrefixPublication'):
        sp.run([sdk/'leanchecker','--fresh',root],cwd=t,env=osenv,check=True)
    return table


def extend(src,prior):
    out=bytearray(prior)
    def load(b):
        base=struct.unpack_from('<Q',b,32)[0]
        size,count=struct.unpack_from('<HH',b,54)
        return next(i for i in range(base,base+size*count,size) if struct.unpack_from('<II',b,i)==(1,6))
    i=load(src);assert i==load(out)
    fields=list(struct.unpack_from('<IIQQQQQQ',out,i))
    delta=(fields[2]-struct.unpack_from('<Q',src,i+8)[0])%256
    assert delta==184
    for j in (2,3,4):fields[j]-=delta
    for j in (5,6):fields[j]+=delta
    struct.pack_into('<IIQQQQQQ',out,i,*fields)
    return bytes(out)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for key in ('product6031','public6031','sdk'):
        ap.add_argument(key,type=lambda p:Path(p).resolve())
    a=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix='add-prefix-comparison-') as tmp:
        w=Path(tmp)
        c4=parent['rebound'](a.product6031,a.public6031,a.sdk,w)
        prefix.build(w/'nix',c4,c4,a.sdk,True)
        t=w/'flat';g=assemble(t,c4,w/'nix')
        f=w/'inputs';f.mkdir()
        gen=parent['PRIOR']; inputs={f'{k}-{bool(entry)}-{hide}':p for k,entry,hide,p in gen['sources'](f)}
        source=inputs['client.so-True-False'].read_bytes()
        for label,back,header in [('terminal-physical','physical',None),('terminal-nobits','nobits',None),('terminal-pht','nobits','nobits'),('terminal-pht-file','nobits','file')]:
            b,offset=shadow(source,gen['FIX']['sections'],back,header=header);assert offset==65400
            inputs[label]=f/label;inputs[label].write_bytes(b)
        for k,src in list(inputs.items()):
            if k.startswith('client.so'):
                inputs[k+'-wide']=parent['adjust'](src,f/(k+'-wide'),0,2)
        inputs['uniform-high']=parent['adjust'](inputs['client.so-False-False'],f/'high',1,1)
        original=inputs['terminal-pht-file']
        wrapper=w/'Main.lean';wrapper.write_text('import Patchelf.Main\n')
        def run(file,target,tier,component='x'):
            return sp.run([a.sdk/'lean','--run',wrapper,'--add-rpath',component,'--output',target,file],env=os.environ|{'LEAN_PATH':str(tier)},capture_output=True,text=True)
        raw={}
        for label,tier in [('prefix',a.product6031),('stored',t)]:
            dest=f/label;run(original,dest,tier).check_returncode();raw[label]=dest
        ext=f/'extension';ext.write_bytes(extend(original.read_bytes(),raw['prefix'].read_bytes()))
        assert sha(ext.read_bytes())=='2a4de6ae358120d998bcd6a337ef2f367508135b9bac804030da7703b94be22d'
        for stage,patches,filename in [('priority',[('product.patch','-p2'),('file.patch','-p1')],'results.json'),
            ('stops',[('stops.patch','-p2')],'stops.json')]:
            g=rebuild(t,g,a.sdk,stage,patches)
            for k,want in json.loads((HERE/filename).read_text()).items():
                src=inputs[k];data=src.read_bytes();dest=f/'out';dest.write_bytes(b'sentinel');stamp=dest.stat().st_mtime_ns
                p=run(src,dest,t,'missing' if k=='uniform-high' else 'x')
                assert src.read_bytes()==data and p.returncode==want[0],(k,p.stderr)
                if want[0]:
                    assert p.stderr.strip()==want[1] and dest.read_bytes()==b'sentinel' and stamp==dest.stat().st_mtime_ns
                else:
                    b=dest.read_bytes();assert sha(b)==want[1] and len(b)==want[2],k
                    assert parent['guest'](dest)==want[3]
                    if stage=='stops' and k=='terminal-pht-file':
                        raw['automatic']=f/'automatic';shutil.copyfile(dest,raw['automatic'])
        raw['extension']=ext
        for label,path in {'source':original,**raw}.items():
            live=sp.check_output([sys.executable,HERE/'live.py',path],text=True).strip()
            expect={'source':'37 100 356 192 254','prefix':'37 100 356 120 252','stored':'37 100 100 192 254',
                    'extension':'37 100 356 192 251','automatic':'37 100 356 192 251'}
            assert live==expect[label]
            if label=='source':continue
            found=sp.check_output([a.sdk/'lean','--run',HERE/'Observe.lean',original,path],env=os.environ|{'LEAN_PATH':str(t)},text=True)
            assert found==(HERE/(label+'.txt')).read_text(),label
        print('Two fresh proof roots per revision, two 17-command matrices, ten old roots, five live guest readings.')
if __name__=='__main__':main()
