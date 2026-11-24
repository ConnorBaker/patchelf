"""Observe the first published file, the first missing filename and the running cache reader."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / 'editor/tests'))
from resolution_note import MAIN

raw, text = b'dir\xff', b'dir\xef\xbf\xbd'
lib = b'libanswer.so'
env = {'PATH': os.defpath, 'LC_ALL': 'C'}


def run(args, cwd, **kwargs):
    return subprocess.run(args, cwd=cwd, env=env, capture_output=True, **kwargs)


def setup(d):
    for sub, n in [(b'old', 17), (raw, 37), (text, 53)]:
        os.mkdir(os.path.join(d, sub))
        run([b'cc', b'-shared', b'-fPIC', b'-nostdlib', b'-Wl,-soname,' + lib, b'-x', b'c', b'-',
             b'-o', sub + b'/' + lib], d, input=f'int package_version(void){{return {n};}}'.encode(), check=True)
    run(['cc','-fPIE','-pie','-x','c','-','-x','none',b'old/'+lib,'-ldl',
         '-Wl,--emit-relocs,-rpath,$ORIGIN/old','-o','source'], d, input=MAIN.encode(), check=True)


def matrix(tool, d, previous):
    src = os.path.join(d, b'source')
    files = (b'first-\xff', b'first-\xef\xbf\xbd', b'last')
    def digest(f):
        with open(os.path.join(d,f), 'rb') as inp:
            return hashlib.file_digest(inp,'sha256').hexdigest()
    def evidence(p):
        return dict(rc=p.returncode, stdout=p.stdout.hex(), stderr=p.stderr.hex())
    initial = digest(b'source')
    cases = []
    for keep in [False, True]:
        for f in files:
            shutil.copy2(src, os.path.join(d,f))
        argv = ([b'--no-clobber-old-sections'] if keep else []) + [
            b'--print-rpath', b'--set-rpath', b'$ORIGIN/'+raw, files[0], b'missing-\xff', files[2]]
        result=run([tool,*argv],d)
        target=files[int(previous)]
        name=text if previous else raw
        expected_provider=b'53' if previous else b'37'
        assert (result.returncode,result.stdout)==(1,b'$ORIGIN/old\n'), result
        missing=b'missing-'+name[3:]
        assert result.stderr==b"patchelf: getting info about '"+missing+b"': No such file or directory\n", result
        assert digest(target)!=initial and all(digest(f)==initial for f in files if f!=target)
        after_edit=digest(target)
        before,after={},{}
        for f in files:
            p=run([b'./'+f],d,check=True)
            before[f.hex()]=evidence(p)
            want=expected_provider if f==target else b'17'
            assert p.stdout==b'provider '+want+b'\n'
        path=run([tool,b'--print-rpath',target],d,check=True)
        assert path.stdout==b'$ORIGIN/'+name+b'\n'
        cache=run([tool,b'--build-resolution-cache',target],d,check=True)
        cache_read=run([b'./'+target],d,check=True)
        line,provider=cache_read.stdout.splitlines()
        desc=bytes.fromhex(line.removeprefix(b'cache ').decode())
        assert b'?'+b'$ORIGIN/'+name in desc and lib+b'\0' in desc
        assert provider==b'provider '+expected_provider
        withheld=os.path.join(d,name,lib)
        os.rename(withheld,withheld+b'.withdrawn')
        try:
            for f in files:
                p=run([b'./'+f],d)
                assert p.returncode==(127 if f==target else 0)
                after[f.hex()]=evidence(p)
        finally:
            os.rename(withheld+b'.withdrawn',withheld)
        cases.append(dict(argv_hex=[a.hex() for a in argv],command=evidence(result),published_file=target.hex(),
            original_sha256=initial,after_edit_sha256=after_edit,after_cache_sha256=digest(target),modes={f.hex():oct(os.stat(os.path.join(d,f)).st_mode & 0o7777) for f in files},
            before_cache_runs=before,unvisited_and_other_spelling_unchanged=all(digest(f)==initial for f in files if f!=target),
            path=evidence(path),cache=evidence(cache),live_cache=evidence(cache_read),descriptor_hex=desc.hex(),after_withdrawal=after))
    raw_map=b'map-'+raw[3:]
    text_map=b'map-'+text[3:]
    for f, contents in [(raw_map,b'name\xfe renamed\nname\xfe repeated\n'),(text_map,b'ordinary renamed\n')]:
        with open(os.path.join(d,f),'wb') as out:
            out.write(contents)
    parse_map=run([tool,b'--rename-dynamic-symbols',raw_map,b'--help'],d)
    if previous:
        assert parse_map.returncode==0 and b'Usage:' in parse_map.stderr+parse_map.stdout
    else:
        assert (parse_map.returncode,parse_map.stdout,parse_map.stderr)==(1,b'',
            b"patchelf: map-\xff:2: Name 'name\xfe' appears twice in the map file\n")
    return dict(multi_file=cases,raw_map_with_distinct_text_spelling=evidence(parse_map))


if __name__=='__main__':
    tools=[os.fsencode(Path(arg).resolve()) for arg in sys.argv[1:]]
    assert len(tools)==3
    with TemporaryDirectory(prefix='patchelf-byte-publication-') as temp:
        d=os.fsencode(temp)
        setup(d)
        records={role:matrix(tool,d,role=='previous') for role,tool in zip(['cpp','previous','compact'],tools)}
    print(json.dumps(records,indent=2))
