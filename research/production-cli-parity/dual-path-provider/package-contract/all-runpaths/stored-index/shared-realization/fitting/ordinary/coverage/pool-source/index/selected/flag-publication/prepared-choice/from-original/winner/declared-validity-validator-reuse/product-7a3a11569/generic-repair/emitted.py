"""Measure whole generated functions, including nested success/failure branches."""
from pathlib import Path
import re
import hashlib

NAMES=['checkOrRepair','repairVersion','validatedRepair','Evidence_place']
def counts(text):
    answer={}
    for name in NAMES:
        pattern=r'LEAN_EXPORT lean_object\* lp_patchelf_Patchelf_CLI_PathOccurrences_'+name+r'\(lean_object\* x_1,[^\n]+?\) \{'
        m=re.search(pattern,text)
        if not m:continue
        begin=m.end();i=begin;depth=1
        while depth:
            depth+=(text[i]=='{')-(text[i]=='}')
            i+=1
        body=text[begin:i]
        answer[name]={k:body.count(k+'(') for k in ['lean_obj_tag','lean_is_exclusive','lean_alloc_ctor']}
        answer[name]['sha256']=hashlib.sha256(body.encode()).hexdigest()
    return answer

def compare(stage,kind,sdk,work):
    from replay import FLAGS,invoke
    name='Patchelf.CLI.PathOccurrences'
    f=Path(*name.split('.')).with_suffix('.lean')
    c=work/(kind+'.c');config=work/(kind+'-setup')/(name+'.json')
    invoke(stage,sdk,sdk/'lean',*FLAGS,'--setup',config,'-c',c,f)
    return counts(c.read_text())
