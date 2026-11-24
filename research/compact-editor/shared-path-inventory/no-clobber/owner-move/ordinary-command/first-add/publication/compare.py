from pathlib import Path
from tempfile import TemporaryDirectory
import argparse, ctypes, gzip, hashlib, json, os, shutil, stat, subprocess

def run(*args, cwd=None):
    return subprocess.run(args, capture_output=True, text=True, cwd=cwd)

def require(*args, cwd=None):
    cp = run(*args, cwd=cwd)
    assert cp.returncode == 0, (args, cp.returncode, cp.stderr)
    return cp.stdout

def sql(path):
    child = """import ctypes, sys
f = ctypes.CDLL(sys.argv[1])
db, stmt = ctypes.c_void_p(), ctypes.c_void_p()
assert f.sqlite3_open(b':memory:', ctypes.byref(db)) == 0
assert f.sqlite3_prepare_v2(db, b'select 37+5', -1, ctypes.byref(stmt), None) == 0
assert f.sqlite3_step(stmt) == 100
print(f.sqlite3_column_int(stmt, 0))
assert f.sqlite3_finalize(stmt) == f.sqlite3_close(db) == 0"""
    return int(require('python3', '-c', child, str(path)))

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def observed(path):
    tags = require('readelf', '-Wd', path)
    return {'tags':[row.strip().split('(',1)[1] for row in tags.splitlines() if '(RUNPATH)' in row or '(RPATH)' in row],
            'cache':'.note.nixos.ldcache' in require('readelf','-SW',path),
            'sql':sql(path)}

def probe(paths, work):
    cpp, lean, library = paths
    src = work / 'sqlite.so'
    shutil.copyfile(library,src)
    inputs = {'absent':src}
    for key, flags, prev in [
            ('present',['--set-rpath','$ORIGIN/x'],'absent'),
            ('empty',['--set-rpath',''],'present'),
            ('cached',['--build-resolution-cache'],'present')]:
        inputs[key]=work/(key+'.so')
        require(cpp,*flags,'--output',inputs[key],inputs[prev])
    old = 1_000_000_000
    new = 2_000_000_000
    tests = []
    def sample(tool, kind, name, flags, access='inplace'):
        seed = inputs[kind]
        with TemporaryDirectory(dir=work) as scratch:
            pkg = Path(scratch)
            so = pkg/'libsqlite3.so.0.8.6'
            shutil.copyfile(seed,so)
            hard = pkg/'hard.so'
            os.link(so,hard)
            link = pkg/'libsqlite3.so.0'
            link.symlink_to(so.name)
            target = so
            operand = {'symlink':link,'hardlink':hard}.get(access,so)
            outfile = []
            if access.startswith('output'):
                target = so if access=='output-self' else (hard if access=='output-hard' else pkg/'output.so')
                if access=='output-symlink':
                    target.symlink_to(hard.name)
                elif access=='output-other':
                    target.write_bytes(seed.read_bytes())
                outfile = ['--output',target]
            os.utime(so,ns=(old,old))
            if target.exists():
                os.utime(target,ns=(old,old))
            if access=='readonly':
                so.chmod(0o444)
            stamp = pkg/'package.sha256'
            require('sh','-c','sha256sum libsqlite3.so.0 > package.sha256',cwd=pkg)
            before_manifest=stamp.read_bytes()
            os.utime(stamp,ns=(new,new))
            (pkg/'Makefile').write_text('package.sha256: libsqlite3.so.0\n\tsha256sum $< > $@\n\t@echo rebuild >> rebuild.log\n')
            assert run('make','-q','package.sha256',cwd=pkg).returncode == 0
            srcino = so.stat().st_ino
            before = digest(so)
            cp = run(tool,*flags,*outfile,operand)
            q=run('make','-q','package.sha256',cwd=pkg)
            assert q.returncode in (0,1)
            require('make','package.sha256',cwd=pkg)
            rebuilt=(pkg/'rebuild.log').exists()
            assert rebuilt == bool(q.returncode)
            assert so.stat().st_ino == hard.stat().st_ino == link.stat().st_ino == srcino
            assert link.is_symlink()
            tests.append(dict(tool='upstream' if tool==cpp else 'lean',source=kind,test=name,access=access,
                 args=flags,code=cp.returncode,stdout=cp.stdout,stderr=cp.stderr.replace(str(pkg),'<pkg>'),
                 source_mtime_changed=so.stat().st_mtime_ns!=old,
                 hard_mtime_changed=hard.stat().st_mtime_ns!=old,
                 target_mtime_changed=target.stat().st_mtime_ns!=old if target.exists() else None,
                 content_changed=target.exists() and digest(target)!=before,
                 make_rebuilt=rebuilt, manifest_changed=stamp.read_bytes()!=before_manifest,
                 before=before,after=digest(target) if target.exists() else None,
                 **(observed(target) if target.exists() else {})))
    for tool in [cpp,lean]:
        for kind,name,flags in [
            ('absent','empty-set',['--set-rpath','']),('absent','empty-add',['--add-rpath','']),
            ('absent','query',['--print-rpath']),('absent','remove',['--remove-rpath']),
            ('absent','shrink',['--shrink-rpath']),('absent','shrink-beats-set',['--shrink-rpath','--set-rpath','']),
            ('absent','remove-beats-add',['--remove-rpath','--add-rpath','']),
            ('absent','no-options',[]),('absent','print-empty-set',['--print-rpath','--set-rpath','']),
            ('empty','same-empty-set',['--set-rpath','']),('empty','same-empty-add',['--add-rpath','']),
            ('present','same-set',['--set-rpath','$ORIGIN/x']),('present','append-empty',['--add-rpath','']),
            ('cached','same-cached',['--set-rpath','$ORIGIN/x']),
            ('cached','clear-cached',['--set-rpath','']),('cached','remove-cached',['--remove-rpath'])]:
            sample(tool,kind,name,flags)
        for io in ('symlink','hardlink','output-self','output-hard','output-symlink','output-other','readonly'):
            sample(tool,'absent','empty-set',['--set-rpath',''],io)
        for io in ('readonly','output-other'):
            sample(tool,'empty','same-empty-set',['--set-rpath',''],io)
        for op in ['--add-rpath','--set-rpath']:
            for mode in ['inplace','readonly','output-other']:
                sample(tool,'absent','first-empty-kept',['--no-clobber-old-sections',op,''],mode)
        sample(tool,'empty','convert-empty-to-rpath',['--force-rpath','--set-rpath',''])
    phases=[]
    available = work/'unversioned.so'
    simple = work/'source.c'
    simple.write_text('int answer(void){return 42;}\n')
    require('cc','-nostdlib','-shared','-fPIC','-o',available,simple)
    debug=work/'separate.debug'
    require('objcopy','--only-keep-debug',src,debug)
    for tool in (cpp,lean):
        for original,opts,prior_write in [
                (debug,['--set-rpath',''],False),
                (available,['--print-rpath','--set-rpath','','--clear-symbol-version','missing'],False),
                (available,['--print-rpath','--add-rpath','','--clear-symbol-version','missing'],True)]:
            inp=work/'phase-input'
            shutil.copyfile(original,inp)
            dest=work/'phase-out'
            dest.write_bytes(b'prior')
            args=['--output',dest] if prior_write else []
            before=digest(inp)
            os.utime(inp,ns=(old,old));os.utime(dest,ns=(old,old))
            proc=run(tool,*opts,*args,inp)
            phases.append(dict(tool='upstream' if tool==cpp else 'lean',args=opts,output=prior_write,
                code=proc.returncode,stdout=proc.stdout,stderr=proc.stderr,
                unchanged_source=before==digest(inp) and inp.stat().st_mtime_ns==old,
                unchanged_destination=dest.read_bytes()==b'prior' and dest.stat().st_mtime_ns==old))
    return dict(phases=phases,natives={'upstream':digest(cpp),'lean':digest(lean)},sources={k:dict(sha256=digest(p),**observed(p)) for k,p in inputs.items()},tests=tests)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    for arg in ('upstream','lean','library','receipt'):
        ap.add_argument(arg,type=Path)
    a=ap.parse_args()
    with TemporaryDirectory() as d:
        results=probe([p.resolve() for p in (a.upstream,a.lean,a.library)],Path(d))
    a.receipt.write_bytes(gzip.compress((json.dumps(results,indent=2)+'\n').encode(),mtime=0))
