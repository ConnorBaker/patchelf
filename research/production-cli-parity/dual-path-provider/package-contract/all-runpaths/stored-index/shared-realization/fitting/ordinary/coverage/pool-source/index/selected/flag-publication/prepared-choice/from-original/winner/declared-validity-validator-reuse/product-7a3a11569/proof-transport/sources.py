"""Assemble the independently frozen 599 proof sources and apply the five candidate repairs."""
import gzip
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
WINNER=HERE.parents[2]
CLASS=WINNER/'class-effect'
STRUCT=WINNER/'original-holes-validity'
CHOICE=WINNER.parents[1]
STORED=CHOICE/'contract-domain/stored-restore'
base=runpy.run_path(str(CLASS/'replay.py'))
old_graph=json.loads(gzip.decompress((CLASS/'599-bindings.json.gz').read_bytes()))
def patch(root,file):
    subprocess.run(['patch','--quiet','-p0','-i',file],cwd=root,check=True)
def prepare(t):
    lo=t/'lib';proof=t/'proof';struct=t/'struct';stored=t/'stored';inline=t/'inline';trailer=t/'trailer'
    for d in [proof,struct,stored,inline,trailer]:d.mkdir()
    oldroot=t/'old';oldroot.mkdir();base['sources'](proof,lo,oldroot,'599',old_graph)
    ref=t/'struct-old';ref.mkdir();runpy.run_path(str(STRUCT/'replay.py'))['sources'](struct,lo,ref)
    encoded=runpy.run_path(str(STORED/'encoded-os/replay.py'))
    encoded['sources'](stored)
    prior=CHOICE/'stored-check-reuse/checked-choice'
    for name in ['clients/api.patch','occurrence-dispatch/clients.patch']:
        subprocess.run(['patch','--quiet','-p1','-i',prior/name],cwd=stored,check=True)
    history=json.loads(gzip.decompress(encoded['HISTORY'].read_bytes()))
    (stored/'MovedParse.lean').write_bytes(subprocess.check_output(['git','-C',encoded['REPO'],'cat-file','blob',history['MovedParse']['blob']]))
    for n in ['EncodedValidity','ValidatedFirst','ValidityCases','ProfileCases']:
        shutil.copyfile(STORED/'encoded-validity'/(n+'.lean'),stored/(n+'.lean'))
    shutil.copyfile(HERE/'ParsedSupport.lean',proof/'ParsedSupport.lean')
    patch(t,HERE/'transport.patch')
    for n in ['PreferredValid','ChoiceValidity']:
        shutil.copyfile(struct/(n+'.lean'),trailer/(n+'.lean'))
    patch(trailer,STRUCT/'trailer-domain.patch')
    for n in ['WireValidation','ChoiceValidity','EncodedValidity']:
        donor=stored if n=='EncodedValidity' else struct
        shutil.copyfile(donor/(n+'.lean'),inline/(n+'.lean'))
    patch(t,HERE/'inline.patch')
