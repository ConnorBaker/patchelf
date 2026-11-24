"""Run private copies of the actual pinned hello and zstd binaries before and after moving them."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

def read(*args):
    return subprocess.check_output(args, cwd='/')

def exercise(root, cpp, edit):
    specs=json.loads((root/'editor/tests/upstream-suite.json').read_text())['installed_interpreter']['cases']
    with TemporaryDirectory(prefix='patchelf-qualified-installed-') as tmp:
        for case in specs:
            src=Path(case['original'])
            assert hashlib.sha256(src.read_bytes()).hexdigest()==case['original_sha256']
            original=read(src,*case['argv'])
            assert original.decode()==case['expected_stdout']
            old=read(cpp,'--print-rpath',src)
            assert old.endswith(b'\n') and len(old)>1
            new=old[:-1]+b':/nonexistent/patchelf-option-review'
            for tool in [cpp,edit]:
                p=Path(tmp)/case['package']
                (p/'bin').mkdir(parents=True)
                (p/'lib').symlink_to(src.parent.parent/'lib',target_is_directory=True)
                dest=p/'bin'/src.name
                result=read(tool,'--no-clobber-old-sections','--print-rpath','--set-rpath',new,'--output',dest,src)
                assert result==old and read(cpp,'--print-rpath',dest)==new+b'\n'
                assert read(dest,*case['argv'])==original
                moved=p.rename(p.with_name(case['package']+'-'+tool.name+'-moved'))
                assert read(moved/'bin'/src.name,*case['argv'])==original
            assert hashlib.sha256(src.read_bytes()).hexdigest()==case['original_sha256']
            print(case['package'],case['original_sha256'],len(old)-1,'->',len(new), 'bytes',case['argv'], 'ran before and after package move')
if __name__=='__main__':
    exercise(*[Path(x).resolve() for x in sys.argv[1:]])
