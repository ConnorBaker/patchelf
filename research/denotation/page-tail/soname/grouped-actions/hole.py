"""Exercise two ordinary grouped edits against the executable's own fixed-offset package reader."""
from pathlib import Path
import argparse, hashlib, json, shutil, subprocess, tempfile

p = argparse.ArgumentParser(description=__doc__)
for key in ('editor', 'validator', 'upstream', 'report'):
    p.add_argument(key, type=lambda s: Path(s).resolve())
a = p.parse_args()
def run(argv):
    return subprocess.run(argv, capture_output=True, text=True, timeout=45)
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
rows = []
with tempfile.TemporaryDirectory(prefix='patchelf-hole-') as tmp:
    work = Path(tmp)
    subprocess.run(['sh',Path(__file__).with_name('build.sh'),work,a.upstream],check=True)
    offset = (work/'offset').read_text()
    record = (work/'payload').read_bytes()
    source = work/'c-first'
    (work/'no-tail').write_bytes(source.read_bytes()[:-1])
    (work/'no-tail').chmod(0o755)
    for src in (source,work/'no-tail'):
        assert run([a.validator,'validate',src]).returncode==0
        assert run([src,offset]).stdout=='retained package record\n'
        for name in ['libtrace.so','very-long-standalone-name-to-grow-DT-SONAME.so']:
            for ops in [[],['--add-needed','libm.so.6'],['--set-rpath','/another/path']]:
                dst=work/'edited';dst.write_bytes(b'sentinel');dst.chmod(0o755)
                cmd=['--set-soname',name,*ops,'--output',dst,src]
                action=run([a.editor,*cmd]);data=dst.read_bytes()
                row=dict(source=sha(src),name=name,operations=ops,exit=action.returncode,
                         error=action.stderr,output=sha(dst),size=len(data),
                         recordOffset=data.find(record),recordCount=data.count(record))
                if action.returncode==0:
                    result=run([dst,offset])
                    row.update(validate=run([a.validator,'validate',dst]).returncode,
                               reader=result.returncode,printed=result.stdout)
                rows.append(row)
a.report.write_text(json.dumps(rows,indent=2)+'\n')
