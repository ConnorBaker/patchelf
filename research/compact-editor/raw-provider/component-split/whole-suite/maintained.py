"""Run the maintained comparison unchanged and count actual guest and NAR executions."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('editor', type=Path)
    parser.add_argument('scanner', type=Path)
    parser.add_argument('record', type=Path)
    args = parser.parse_args()
    tests = Path(__file__).resolve().parents[5] / 'editor/tests'
    sys.path.insert(0, str(tests))
    import comparison

    editor, scanner = args.editor.resolve(), args.scanner.resolve()
    counts = Counter()
    tools = {'editor': digest(editor), 'scanner': digest(scanner)}

    def audit(event, argv):
        if event != 'subprocess.Popen':
            return
        path = Path(argv[0])
        role = 'other'
        if path == editor:
            role = 'editor'
        elif path == scanner:
            role = 'scanner'
        elif path.name == 'patchelf' and path.parent.name == 'upstream':
            role = 'cpp'
        elif path.name.startswith('qemu-') or path.name == 'readelf':
            role = path.name
        counts[role] += 1
        if role != 'other' and role not in tools and path.is_file():
            tools[role] = digest(path)

    sys.addaudithook(audit)
    sys.argv = [str(tests / 'comparison.py'), str(editor), '--nix-scanner', str(scanner)]
    comparison.main()
    want = {'qemu-aarch64_be': 16, 'qemu-arm': 29, 'qemu-armeb': 20, 'qemu-i386': 33, 'scanner': 10}
    for role, n in want.items():
        assert counts[role] == n, (role, counts[role], n)
    sources = {p.name: digest(p) for p in sorted(tests.iterdir()) if p.suffix in ('.py', '.c')}
    args.record.write_text(json.dumps({'counts': dict(sorted(counts.items())), 'tools': tools, 'tests': sources}, indent=2)+'\n')
