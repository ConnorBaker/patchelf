"""Check no-input dispatch, private file outputs, and partial multi-file effects."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def inspect(tool, source_bytes, folder):
    src, out, bad = (folder/n for n in ('first','out','second'))
    src.write_bytes(source_bytes)
    src.chmod(0o751)
    bad.write_bytes(b'ordinary text')
    base = '--no-sort'
    def call(name, argv, expected=None):
        p = subprocess.run([tool,*argv],cwd=folder,capture_output=True,env={'LC_ALL':'C','PATH':os.defpath})
        if expected is not None:
            assert (p.returncode,p.stdout,p.stderr)==expected,(name,p)
        return dict(name=name,rc=p.returncode,stdout=p.stdout.decode(),stderr=p.stderr.decode(),
                    file=hashlib.sha256(src.read_bytes()).hexdigest(),mode=oct(src.stat().st_mode & 0o777),
                    out=(hashlib.sha256(out.read_bytes()).hexdigest() if out.exists() else None),
                    out_mode=oct(out.stat().st_mode & 0o777) if out.exists() else None)
    ok=(0,b'',b'')
    missing=(1,b'',b'patchelf: missing filename\n')
    out.write_bytes(b'prior');out.chmod(0o640)
    rows=[call('no file',[base],missing),call('repeated no file',[base,base],missing),
          call('no file with output',[base,'--print-rpath','--output',out],missing)]
    assert out.read_bytes()==b'prior' and out.stat().st_mode & 0o777==0o640
    before=src.stat().st_mtime_ns
    rows.append(call('flag alone',[base,src],ok))
    assert src.read_bytes()==source_bytes and src.stat().st_mtime_ns==before
    for existing in (True,False):
        if not existing:out.unlink()
        rows.append(call('existing output' if existing else 'fresh output',[base,'--output',out,src],ok))
        assert out.read_bytes()==source_bytes and out.stat().st_mode & 0o777 == (0o640 if existing else 0o755)
    wanted=b'$ORIGIN/private'
    old=subprocess.check_output([tool,'--print-rpath',src])
    out.write_bytes(b'prior'); out.chmod(0o640)
    rows.append(call('compound read and write',[base,'--print-rpath','--set-rpath',wanted,'--output',out,src],
                     (0,old,b'')))
    assert subprocess.check_output([tool,'--print-rpath',out])==wanted+b'\n' and out.stat().st_mode & 0o777==0o640
    assert src.read_bytes()==source_bytes
    rows.append(call('two files with malformed second',[base,'--print-rpath','--set-rpath',wanted,src,bad]))
    assert rows[-1]['rc']==1 and rows[-1]['stdout'].encode()==old and rows[-1]['stderr']
    assert subprocess.check_output([tool,'--print-rpath',src])==wanted+b'\n' and src.stat().st_mode & 0o777==0o751
    assert bad.read_bytes()==b'ordinary text'
    return rows

if __name__=='__main__':
    os.umask(0o022)
    with tempfile.TemporaryDirectory() as t:
        root=Path(t)
        fixture=Path(sys.argv[1]).read_bytes()
        rows={}
        for name in sys.argv[2:]:
            tool=Path(name).resolve()
            folder=root/tool.name
            folder.mkdir()
            rows[tool.name]=inspect(tool,fixture,folder)
        print(json.dumps(rows,indent=2))
