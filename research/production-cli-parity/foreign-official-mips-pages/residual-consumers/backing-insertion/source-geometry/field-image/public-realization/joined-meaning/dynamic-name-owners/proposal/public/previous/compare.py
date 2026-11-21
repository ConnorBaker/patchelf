"""Check exact compiler IR, allowing a bijection only at internal function references."""
import json
from pathlib import Path
import sys
sys.setrecursionlimit(100000)
ENTRY = "Patchelf.Research.Growth.Previous.file"
def graph(path):
    table = {}
    for line in path.read_text().splitlines():
        if line.startswith("MISSING "):
            raise ValueError(line)
        name, decl, used = json.loads(line)
        assert name not in table
        table[name] = decl, used
    return table
def compare(a,b):
    old, new = graph(a), graph(b)
    names,seen = {},set()
    todo = [(ENTRY,ENTRY)]
    while todo:
        x,y=todo.pop()
        if x in names:
            assert names[x]==y,(x,y)
            continue
        assert y not in seen,(x,y)
        names[x]=y
        seen.add(y)
        todo.extend(zip(old[x][1],new[y][1],strict=True))
    assert set(names)==set(old) and seen==set(new)
    def rename_calls(node):
        if isinstance(node,list):
            for value in node:
                rename_calls(value)
        elif isinstance(node,dict):
            for tag in ("fap","pap"):
                if tag in node:
                    ref=node[tag]; ref["c"]=names[ref["c"]]
            for value in node.values():
                rename_calls(value)
    for x,y in names.items():
        decl=old[x][0]
        if "extern" in decl:
            assert x==y,(x,y,"external function name")
        else:
            fun=decl["fdecl"]
            assert fun["f"]==x
            fun["f"]=y
            rename_calls(fun["body"])
        assert decl==new[y][0],(x,y)
    return dict(functions=len(names),internalRenames=sum(x!=y for x,y in names.items()))
if __name__=="__main__":
    print(compare(*(Path(p) for p in sys.argv[1:])))
