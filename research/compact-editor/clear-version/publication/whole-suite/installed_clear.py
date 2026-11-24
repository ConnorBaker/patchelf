"""Read CLEAR's filesystem effects through a hard link to a private copy of installed libz."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def observe(tool, library, plain, d):
    alias, file = d/'alias.so', d/'lib.so'
    shutil.copyfile(library, file)
    file.chmod(0o751)
    os.link(file, alias)
    rows = {}
    for case, subject, args in [
        ('no-request', file, []),
        ('miss', file, ['--clear-symbol-version', 'absent-in-libz']),
        ('hit', file, ['--clear-symbol-version', 'inflateReset2']),
        ('repeat', file, ['--clear-symbol-version', 'inflateReset2']),
        ('missing-table', plain, ['--clear-symbol-version', 'absent-in-libz']),
        ('readonly-miss', file, ['--clear-symbol-version', 'absent-in-libz']),
    ]:
        if case == 'readonly-miss':
            file.chmod(0o444)
        os.utime(subject, ns=(123456789, 123456789))
        original = digest(subject)
        mode = subject.stat().st_mode & 0o777
        result = subprocess.run([tool, *args, subject], text=True, capture_output=True)
        observer = alias if subject == file else subject
        assert subject.samefile(observer) and (observer.stat().st_mode & 0o777) == mode
        rows[case] = dict(rc=result.returncode, stderr=result.stderr.replace(str(d.parent), '$WORK'),
                          stdout=result.stdout, before=original, after=digest(observer),
                          mode=oct(mode), mtime=observer.stat().st_mtime_ns)
    return rows


if __name__ == '__main__':
    library, cpp, previous, compact = map(Path, sys.argv[1:])
    assert os.geteuid() != 0, 'read-only controls require an unprivileged caller'
    library_hash = digest(library)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        plain = work/'plain.so'
        subprocess.run(['cc', '-x', 'c', '-', '-fPIC', '-shared', '-nostdlib', '-o', plain],
                       input=b'int available(void){return 4;}\n', check=True)
        results = {}
        for name, tool in [('cpp', cpp), ('previous', previous), ('compact', compact)]:
            d = work/name
            d.mkdir()
            rows = results[name] = observe(tool, library, plain, d)
            for case, r in rows.items():
                assert r['stdout'] == '' and (r['before'] != r['after']) == (case == 'hit'), (name, case, r)
                failed = case == 'missing-table' or (case == 'readonly-miss' and name != 'previous')
                assert bool(r['rc']) == failed, (name, case, r)
                rewrite = case == 'hit' or (case in ('miss', 'repeat') and name != 'previous')
                assert (r['mtime'] != 123456789) == rewrite, (name, case, r)
        assert digest(library) == library_hash
        print(json.dumps(results, indent=2))
