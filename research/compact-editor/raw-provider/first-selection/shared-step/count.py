"""Report project-attributed constants, body/type reachability and source-anchored definitions."""
import re
from pathlib import Path
import sys

def read(editor, tsv):
    graph, declarations = {}, {}
    for line in tsv.read_text().splitlines():
        module, name, display, span, deps = line.split('\t')
        graph[name] = deps.split()
        if span == '-':
            continue
        first, last = map(int, span.split(','))
        base = editor if module == 'Main' or module.startswith('Editor.') else editor/'proofs'
        src = (base/(module.replace('.', '/')+'.lean')).read_text().splitlines()
        for row in src[first-1:last]:
            match = re.search(r"\b(def|theorem|abbrev|opaque|structure|inductive)\s+([\w.?!']+)(?=[\s(:{\[]|$)", row)
            if match and (display == match[2] or display.endswith('.'+match[2])):
                declarations[name] = (display, 'private' in row.split(match[1], 1)[0])
                break
    return graph, declarations

def walk(edges, roots):
    seen, pending = set(), list(roots)
    while pending:
        name = pending.pop()
        if name in edges and name not in seen:
            pending.extend(edges[name])
            seen.add(name)
    return seen

def report(editor, tsv):
    edges, declarations = read(editor, tsv)
    registry = set(re.findall(r'``([A-Za-z_.][\w.]+)', (editor/'proofs/Audit.lean').read_text()))
    cli = walk(edges, ['main', 'mainBytes'])
    registered = walk(edges, cli | registry)
    public = walk(edges, registered | {n for n, (_, private) in declarations.items() if not private})
    unused = [display for n, (display, private) in declarations.items() if private and n not in public]
    assert len(registry & edges.keys()) == 24 and unused == ['Editor.Dynamic.Image.operands_pool'], unused
    return dict(constants=len(edges), cli=len(cli), registered=len(registered),
                registered_and_public=len(public), source_anchors=len(declarations), unused=unused)

if __name__ == '__main__':
    print(report(Path(sys.argv[1]), Path(sys.argv[2])))
