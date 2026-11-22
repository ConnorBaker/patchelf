"""Rebind only the causal reverse cone of the two changed production modules."""
import argparse
import concurrent.futures
import gzip
import hashlib
import json
import os
import pathlib
import runpy
import shutil
import subprocess
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
ORIGINAL = json.load(gzip.open(HERE.parent / 'bindings.json.gz'))
NEW = json.load(gzip.open(HERE / 'bindings.json.gz'))
PROGRAMS = {'Exercise', 'Benchmark', 'Qualified', 'Discriminate'}


def digest(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()


def stem(n):
    return n.replace('.', '/')


def build(sdk, parent, out):
    graph = NEW['modules']
    changed = set(graph) - set(ORIGINAL['modules'])
    for n, r in ORIGINAL['modules'].items():
        for ext, expect in {'.lean': r['source'], **r['facets']}.items():
            f = parent / (stem(n) + ext)
            assert digest(f) == expect, (f,expect)
        if graph[n]['source'] != r['source']:
            changed.add(n)
    while True:
        more = {n for n,r in graph.items() if set(r['direct']) & changed} - changed
        if not more:
            break
        changed.update(more)
    for n, r in ORIGINAL['modules'].items():
        for ext in ['.lean', *([] if n in changed else r['facets'])]:
            f = parent / (stem(n) + ext)
            dst = out / f.relative_to(parent)
            dst.parent.mkdir(exist_ok=True,parents=True)
            if ext == '.lean':
                shutil.copyfile(f,dst)
            else:
                try:
                    os.link(f.resolve(),dst)
                except OSError:
                    shutil.copyfile(f,dst)
    for patch in ['product.patch','clients.patch']:
        subprocess.run(['patch','--quiet','-p1','--input',HERE / patch],cwd=out,check=True)
    for n in set(graph) - set(ORIGINAL['modules']):
        shutil.copyfile(HERE / (n + '.lean'),out / (n + '.lean'))
    (out.parent/'version').write_bytes((parent/'version').read_bytes() if (parent/'version').is_file() else subprocess.check_output(
        ['git','-C',next(p.parent for p in HERE.parents if p.name=='research'),'show','15113183:version']))
    env = os.environ | {'LEAN_PATH':str(out),'PATH':str(sdk)+os.pathsep+os.environ['PATH']}
    def imports(n):
        p = stem(n) + '.lean'
        assert digest(out / p) == graph[n]['source'],n
        lines = subprocess.check_output([sdk/'lean','--deps',p],cwd=out,env=env,text=True).splitlines()
        found = sorted({'.'.join(pathlib.Path(l).relative_to(out).with_suffix('').parts)
                        for l in lines if pathlib.Path(l).is_relative_to(out)})
        assert found == graph[n]['direct'],(n,found)
    def compile(n):
        if n=='Qualified':
            return  # executes #eval; run with its actual parameters below
        src = stem(n) + '.lean'
        output = [] if n in PROGRAMS else ['-o',stem(n)+'.olean']
        subprocess.run([sdk/'lean','-DwarningAsError=true','-DmaxHeartbeats=200000',*output,src],
                       cwd=out,env=env,check=True)
        for suffix,sha in graph[n]['facets'].items():
            assert digest(out/(stem(n)+suffix)) == sha,(n,suffix)
    pending = set(changed)
    with concurrent.futures.ThreadPoolExecutor(3) as pool:
        while pending:
            ready = sorted(n for n in pending if not (set(graph[n]['direct']) & pending))
            assert ready
            list(pool.map(compile,ready))
            pending.difference_update(ready)
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        list(pool.map(imports,graph))
    for n in ['SameRun','PackageResult']:
        subprocess.run([sdk/'leanchecker','--fresh',n],cwd=out,env=env,check=True)
    return env


def controls(sdk,work,out,upstream,files,env):
    # Use the original argument/destination, Nix and upstream fixtures; replace
    # just the driver source with the changed registration and both-mode policy.
    code = (HERE.parent/'controls.py').read_text()
    assert code.count('source/f,*args') == 1
    old = {}
    exec(compile(code.replace('source/f,*args','pathlib.Path(lower)/f,*args'),'controls.py','exec'),old)
    expected=json.loads((HERE/'cases.json').read_text())
    result=old['execute'](sdk,work,str(out),HERE.parent,upstream,files,False)
    result.pop('inProcessNs')
    assert result == expected['matched']
    installed='/nix/store/902qbyjwb8saym3b589njx7nsqifaajc-patchelf-stored-libz-package/libz.so.1'
    dst=work/'installed-out'
    dst.write_bytes(b'untouched')
    cmd=[sdk/'lean','--run','Exercise.lean','both','bare',installed,dst,'$ORIGIN/new','']
    r=subprocess.run(cmd,cwd=out,env=env,text=True,capture_output=True)
    assert [r.returncode,r.stdout,r.stderr,digest(dst)] == expected['libz']['new']
    domains={}
    for label,f,text in [('two',files/'pkg/main.so','sampled'),('prefix',files/'prefix.so','A'*96),
                         ('missing',files/'pkg/main.so','not-stored-anywhere'),('libz',installed,'$ORIGIN/new')]:
        for keep in ['bare','keep']:
            val='|'.join([str(f),str(dst),text,keep])
            r=subprocess.run([sdk/'lean','-DwarningAsError=true','Qualified.lean'],cwd=out,
                             env=env|{'QUALIFIED':val},capture_output=True,text=True)
            domains[label+'-'+keep]=[r.returncode,r.stdout.splitlines()[:1]]
    assert domains == json.loads((HERE.parent/'domains.json').read_text()), domains
    subprocess.run([sdk/'lean','--run','Exercise.lean','both','noclobber',files/'pkg/main.so',dst,'sampled',''],cwd=out,env=env,check=True)
    got=subprocess.check_output([sdk/'lean','--run','Discriminate.lean',files/'pkg/main.so',dst],cwd=out,env=env,text=True)
    assert got.strip()=='same size true; same header true; same role meaning false; role on changed bytes true'
    print('PASS 20 normal/fault controls, 5 upstream outputs, installed libz, 8 source qualifications and changed role election')


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    for key in ['sdk','enrolled_parent','upstream']:
        ap.add_argument(key,type=pathlib.Path)
    a=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix='shared-role-reading-') as tmp:
        work=pathlib.Path(tmp).resolve()
        out=work/'flat';out.mkdir()
        env=build(a.sdk.resolve(),a.enrolled_parent.resolve(),out)
        files=work/'files'
        runpy.run_path(str(HERE.parents[2]/'replay.py'))['fixtures'](files)
        controls(a.sdk.resolve(),work,out,a.upstream.resolve(),files,env)
