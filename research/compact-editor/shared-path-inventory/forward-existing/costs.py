from pathlib import Path
import subprocess as sp,re,json
rev="1621f48b80cfb7032170476f48c108aba22ed255"
def rows(repo, tree, mode, roots):
    modules={}
    files=sp.check_output(['git','-C',repo,'ls-tree','-r','--name-only',rev,'editor']).decode().splitlines()
    for f in files:
        p=Path(f)
        if p.suffix!='.lean' or p.name=='lakefile.lean':continue
        if mode=='base':
            src=sp.check_output(['git','-C',repo,'show',rev+':'+f]).decode()
        else:src=(tree/p).read_text()
        m='.'.join(p.relative_to('editor/proofs' if p.is_relative_to('editor/proofs') else 'editor').with_suffix('').parts)
        modules[m]=src
    for m in ('OrdinarySource','FileSource','Remain'):
        if mode=='base':continue
        p=tree/'editor/proofs/Remain.lean' if m=='Remain' else tree/(m+'.lean')
        if p.is_file():modules[m]=p.read_text()
    seen=set()
    def imp(m):
        if m in seen or m not in modules:return
        seen.add(m)
        for child in re.findall(r'^import ([A-Za-z0-9_.]+)',modules[m],re.M):imp(child)
    for x in roots:imp(x)
    cost=lambda ms:sum(len(modules[m].splitlines()) for m in ms)
    measured=seen-{'Audit','Remain'}
    return dict(roots=roots,lean=cost(measured),audit_harness=cost(seen-measured),modules=sorted(measured))
if __name__=='__main__':
    import sys
    repo=sys.argv[1];w=Path.cwd()
    a=rows(repo,w/'ablation','abl',['Remain'])
    shared=a['roots']; del shared
    retain=['SourceFile','Published','FlagFile','ClearedWord','Editor.TerminalRow','NoSort','ClearFile','Warning','AbiFile']
    ref=rows(repo,w,'base',['Audit'])
    trial=rows(repo,w,'trial',retain+['FileSource'])
    j={'reference':ref,'ablation':a,'trial':trial,'reference_native':rows(repo,w,'base',['Main']),'trial_native':rows(repo,w,'trial',['Main']),'ablation_native':rows(repo,w/'ablation','abl',['Main'])}
    for n,obj in j.items(): print(n,obj['lean'],obj['audit_harness'])
    (w/'costs.json').write_text(json.dumps(j,indent=2)+'\n')
