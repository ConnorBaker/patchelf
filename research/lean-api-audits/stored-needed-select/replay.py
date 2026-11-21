"""Rebuild the nine-module product lower and check the cross-revision selector law."""
from pathlib import Path
import argparse
import os
import subprocess
import tempfile

OLD = '5073ab0a21b48afb9ef2b8bf390f7a664898958b'
NEW = 'c15fe951d227691d00cd9229ba7eeb911ede6ab1'
FINAL = '87a36c08603b3eb9d66351c56a867c80dec9245e'
MODULE = 'Patchelf.Elf.StoredNeeded'
def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('repo', type=Path)
    parser.add_argument('sdk_bin', type=Path)
    args = parser.parse_args()
    sdk = args.sdk_bin.resolve()
    def source(commit, module):
        path = 'lean/' + module.replace('.', '/') + '.lean'
        return subprocess.check_output(['git', '-C', args.repo.resolve(), 'show', f'{commit}:{path}']).decode()
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        env = dict(os.environ, PATH=str(sdk) + ':' + os.environ['PATH'], LEAN_PATH=str(work))
        def run(*cmd):
            subprocess.run(cmd, env=env, cwd=work, check=True)
        built = set()
        def build(module):
            if module in built:
                return
            s = source(FINAL, module)
            assert s == source(NEW, module)
            if module != MODULE:
                assert s == source(OLD, module)
            for line in s.splitlines():
                words = line.strip().split()
                if 'import' in words:
                    for dep in words[words.index('import')+1:]:
                        if dep.startswith('Patchelf.'):
                            build(dep)
            file = Path(module.replace('.', '/') + '.lean')
            (work/file).parent.mkdir(parents=True, exist_ok=True)
            (work/file).write_text(s)
            run('lean', '-DwarningAsError=true', '-o', file.with_suffix('.olean'), file)
            built.add(module)
        build(MODULE)
        assert len(built) == 9
        old, new = source(OLD, MODULE), source(NEW, MODULE)
        a = old.index('def select (size')
        b = new.index('def selectWith ')
        assert old[:a] == new[:b] and old[old.index('abbrev Value'):] == new[new.index('abbrev Value'):]
        prior = old[a:old.index('abbrev Value')]
        (work/'Old.lean').write_text('import Patchelf.Elf.StoredNeeded\nnamespace Patchelf.Elf.StoredNeeded\nopen ClassView\n'
                                     + prior.replace('def select (size', 'def prior (size', 1) + 'end Patchelf.Elf.StoredNeeded\n')
        def named(body, header, name, link):
            body = body.replace(header, 'private def ' + name, 1)
            return body[:body.index('  let linked :=')] + '  let linked := ' + link + ' v size\n' + body[body.index('  let ds ←'):]
        queries = named(prior, 'def select', 'prev', 'oldLink') + named(new[b:new.index('def select :=', b)], 'def selectWith', 'now', 'newLink')
        proof = Path(__file__).with_name('Equality.lean.in').read_text()
        (work/'Eq.lean').write_text(proof.replace('-- GENERATED: named queries', queries))
        for n in ['Old', 'Eq']:
            run('lean', '-DwarningAsError=true', '-o', n+'.olean', n+'.lean')
        run('leanchecker', 'Eq')

if __name__ == '__main__':
    main()
