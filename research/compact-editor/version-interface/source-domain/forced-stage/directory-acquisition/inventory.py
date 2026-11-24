from pathlib import Path
import re,sys,collections
root=Path(sys.argv[1]); modules={}
for f in [root/'Main.lean',*list((root/'Editor').rglob('*.lean')),*list((root/'proofs').glob('*.lean'))]:
    name=f.stem if f.parent==root/'proofs' else '.'.join(f.relative_to(root).with_suffix('').parts)
    modules[name]=f
def visit(seed):
    done=set();live=[seed]
    while live:
        name=live.pop()
        if name in done: continue
        done.add(name)
        for imp in re.findall(r'^import\s+([\w.]+)',modules[name].read_text(),re.M):
            if imp in modules:live.append(imp)
    return done
main=visit('Main'); clients=visit('Audit')-main-{'Audit'}
def add(groups,n,group):
    groups[group].append((n,len(modules[n].read_bytes().splitlines())))
def sort(n):
    if n in ('Main','Editor.Output'):return 'CLI, response files and publication'
    if n.startswith('Editor.Resolution') or 'SearchPath' in n:return 'cache notes and package directory search'
    if n in ('Editor.Header','Editor.AreaQuery','Editor.Section'):return 'directory, sections and byte queries'
    if n in ('Editor.Interpreter','Editor.Stack'):return 'interpreter/stack'
    if 'Symbol' in n or n=='Editor.Versions':return 'symbols, version and hashes'
    return n
def ps(n):
    if n.startswith('Editor.'):return 'registered library theorem files'
    if n in ('FirstPath','Recorded','FileRealization','NixFixup','NixPackage'):return 'first-name and Nix package constructions'
    if n in ('ClearFile','ClearedWord','NoSort','AbiFile','Warning','FlagFile','OneInput','Published','Snapshot'):return 'public file, flags and cache'
    return 'fitting names, original resident and compound wheel'
for title,names,fn in [('main',main,sort),('union beyond Main',clients,ps)]:
    groups=collections.defaultdict(list)
    for n in names:add(groups,n,fn(n))
    print(title,sum(k for val in groups.values() for _,k in val))
    for g,vs in sorted(groups.items()):print(' ',g,sum(i for _,i in vs))
