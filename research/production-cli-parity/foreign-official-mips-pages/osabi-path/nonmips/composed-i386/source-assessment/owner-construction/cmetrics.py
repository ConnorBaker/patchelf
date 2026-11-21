"""Static allocation sites in Lean-generated C, counting each local callee once."""
import hashlib
import json
import re
import sys
from pathlib import Path


def cstats(path):
    source = path.read_bytes()
    lines = source.decode().splitlines()
    functions = {}
    for start, line in enumerate(lines):
        if not line.endswith(' {'):
            continue
        name = re.search(r'\b(l_\w+)\([^;]*\) \{$', line)
        if name is None:
            continue
        depth = 1
        for end in range(start + 1, len(lines)):
            code = re.sub(r'"(?:\\.|[^"\\])*"', '', lines[end])
            depth += code.count('{') - code.count('}')
            if depth == 0:
                break
        functions[name[1]] = '\n'.join(lines[start:end + 1])

    def reachable(root):
        seen = set()
        pending = [root]
        while pending:
            name = pending.pop()
            if name in seen or name not in functions:
                continue
            seen.add(name)
            pending.extend(re.findall(r'\b(l_\w+)\(', functions[name]))
        text = '\n'.join(functions[name] for name in seen)
        return dict(localFunctions=len(seen), constructorSites=text.count('lean_alloc_ctor('),
                    closureSites=text.count('lean_alloc_closure('))

    result = dict(bytes=len(source), lines=len(lines), source=hashlib.sha256(source).hexdigest())
    if 'ClassPlacement' in path.name:
        prefix = 'l_Patchelf_Elf_ClassView_'
        setter = prefix + 'insertDynamicString'
        result['setterDirect'] = {op: functions[setter].count(op)
                                  for op in ('lean_alloc_ctor(', 'lean_alloc_closure(')}
        result.update(owner=reachable(prefix+'transportOwners'), setter=reachable(setter))
    return result


if __name__ == '__main__':
    print(json.dumps({p.name: cstats(p) for p in map(Path, sys.argv[1:])}, indent=2))
