import hashlib, json, os, subprocess, sys
from pathlib import Path

def graph(roots, sdk, source, lower):
    env = os.environ | {'LEAN_PATH': os.pathsep.join(map(str,(source,lower)))}
    result = {}
    def visit(olean):
        root = source if olean.is_relative_to(source) else lower
        name = str(olean.relative_to(root).with_suffix('')).replace('/','.')
        if name in result:
            return name
        src = olean.with_suffix('.lean')
        deps = subprocess.check_output([sdk/'lean','--deps',src],env=env).decode().splitlines()
        edges = [visit(p) for dep in deps if (p:=Path(dep)).is_relative_to(source) or p.is_relative_to(lower)]
        digest = lambda file: hashlib.sha256(file.read_bytes()).hexdigest()
        result[name] = dict(source=digest(src),olean=digest(olean),lines=len(src.read_bytes().splitlines()),deps=edges)
        return name
    for root in roots: visit(source/(root+'.olean'))
    return result
