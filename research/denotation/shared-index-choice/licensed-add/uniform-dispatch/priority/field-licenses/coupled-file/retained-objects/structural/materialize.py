"""Materialize the additional structural clients over the exact 2038804be GNU file graph."""
import json
from pathlib import Path
import shutil
import subprocess

HERE=Path(__file__).resolve().parent
ROOT=next(p for p in HERE.parents if (p/'research/current-plan.json').is_file())
ROLES=ROOT/'research/denotation/page-tail/soname/mixed/ordered-cuts/from-original/prepared/role-names'
VERSIONS=HERE.parents[3]/'coupled-versions'
POLICIES=HERE.parents[1]/'structural-policy'
FILES=['RoleElection','SourceNames','RoleSites']
SYMBOLS=['DecodeCore','Refinement','SymbolIndices','SymbolShape','SymbolRoles']
KEYED=['Roster','Referents']
VERS=['NoVersym','NoVersionRoles','PolicyAbsent','OriginalVersion']
POL=['RoleShape','PolicyPlacement','PolicyAlgebra','StructuralPolicy']

def upper(dest:Path, adapted=True):
    dest.mkdir(parents=True,exist_ok=True)
    def copy(dir,name):
        shutil.copyfile(dir/(name+'.lean'),dest/(name+'.lean'))
    def patch(file):
        subprocess.run(['patch','-s','-p0','-i',file],cwd=dest,check=True)
    def git(path):
        return subprocess.check_output(['git','-C',ROOT,'show',path])
    for n in FILES:copy(ROLES,n)
    for n in SYMBOLS:copy(ROLES/'symbols',n)
    for n in KEYED:copy(ROLES/'symbols/role-indexed',n)
    patch(ROLES/'symbols/role-indexed/sites.patch')
    for n,(rev,source) in json.loads((VERSIONS/'sources.json').read_bytes()).items():
        if n not in VERS:continue
        f=dest/(n+'.lean')
        f.write_bytes(git(rev+':'+source))
        d=VERSIONS/(n+'.patch')
        if d.is_file():subprocess.run(['patch','--quiet',f,d],check=True)
    copy(VERSIONS,'OriginalVersion')
    for n in POL:copy(POLICIES,n)
    (dest/'PathRoleRequest.lean').write_bytes(git('2038804be:lean/Patchelf/Elf/PathRoleRequest.lean'))
    copy(HERE.parent,'ReadyVerdict')
    if adapted:
        patch(HERE/'adapt.patch')
        for n in ['Plain','StructuralReady','NameView','ProjectedNames','NameControl']:copy(HERE,n)
        # Same command source and driver as the preceding publication proof.
        for n in ['Joined','JoinedCase']:copy(HERE.parents[1],n)
