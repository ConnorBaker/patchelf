"""Verify the frozen parent or reconstruct it, validate the source join, then test its actual consumers."""
import argparse
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tempfile

here = Path(__file__).resolve().parent
support = here.parent
pool = support.parent
prior = support/'complete-election'
shared = pool.parent/'pool-source'
receipt = json.loads((here/'results.json').read_text())
parent = json.loads(gzip.decompress((support/'bindings.json.gz').read_bytes()))
previous = json.loads((prior/'receipts.json').read_text())['compiled']
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('sdk',type=Path)
parser.add_argument('--flat-parent',type=Path,help='reuse an authentic flat83; otherwise build the required closure')
parser.add_argument('--cases',nargs='*',choices=list(receipt['cases']),default=list(receipt['cases']))
parser.add_argument('--native',action='store_true',help='also rebind the downstream research closure to the actual 698 native module')
parser.add_argument('--source-audit',action='store_true',help='reconstruct and check all sources, then exit')
args=parser.parse_args()
sys.dont_write_bytecode=True
sdk=args.sdk.resolve()
def git(*cmd):
    return sp.check_output(['git','-C',here,*cmd])
def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()
def load(f):
    spec=importlib.util.spec_from_file_location('generation_'+f.parent.name,f)
    obj=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj
def generated(work):
    gen=load(pool/'lean/generate.py')
    original=git('show','b1fdcd3026753cf6f79779607988bca012a5817a:lean/Patchelf/Elf/MappedPathSet.lean').decode()
    parts=gen.code(original)
    data={'Single':'import Patchelf.Elf.MappedPathSet\nopen Patchelf Elf ClassView StoredNeeded\nnamespace Patchelf.Elf.ClassView.MappedPathSet.Single\n'+''.join(parts[:2])+'end Patchelf.Elf.ClassView.MappedPathSet.Single\n',
          'Owners':gen.owners(original),'Readable':gen.readability(git('cat-file','blob','f52fd69c4e99a8f6c4a2d9645f47def3f58abe97').decode()),
          'IndexSchedule':load(shared/'index/schedule.py').make(original),
          'Symbols':git('cat-file','blob','cfb31c8a5d56a30571e7fef3395ae3bd4171a711').decode().replace('import ImportReadings','import Names')
            .replace(' VersionSupport.PoolRecords','').replace('((StringTable.mk pool).appendPathBytes text).bytes','(pool ++ text)')
            .replace('appends (StringTable.mk pool) text _ v hv','Research.ProductionInsertion.retained_pool_read pool text _ v hv')}
    for n,s in data.items(): (work/(n+'.lean')).write_text(s)
    load(shared/'schedule.py').generate(original,work/'Schedule.lean')
with tempfile.TemporaryDirectory(prefix='nominal-698-retention-') as tmp:
    work=Path(tmp).resolve()
    env=os.environ|{'LEAN_PATH':str(work),'PATH':str(sdk)+os.pathsep+os.environ['PATH']}
    def run(*cmd):
        r=sp.run(cmd,cwd=work,env=env,text=True,capture_output=True)
        if r.returncode:
            sys.stderr.write(r.stdout+r.stderr)
            r.check_returncode()
        return r.stdout.strip()
    assert run(sdk/'lean','--version')==receipt['sdk']
    generated(work)
    records=parent|previous|receipt['compiled']
    for n,direct in receipt['actualDirectCorrections'].items():
        records[n]=records[n]|{'direct':direct}
    cold={} if args.flat_parent else json.loads((here/'cold-facets.json').read_text())
    built=set()
    reloc='Patchelf.Elf.SourceInsertion.Relocations'
    for n,entry in records.items():
        f=Path(*n.split('.')).with_suffix('.lean')
        dest=work/f
        dest.parent.mkdir(parents=True,exist_ok=True)
        if n.startswith('Patchelf.'):
            rev='b1fdcd3026753cf6f79779607988bca012a5817a' if n=='Patchelf.Elf.MappedPathSet' else receipt['product']
            dest.write_bytes(git('show',rev+':lean/'+str(f)))
        elif n in receipt['parentBlob']:
            dest.write_bytes(git('cat-file','blob',receipt['parentBlob'][n]))
        elif n=='NameCore':
            dest.write_bytes(git('cat-file','blob','024f7084541c462fd61d0252bd7b1b27f57e87ce'))
        elif n in previous:
            group=support/'declared-roster' if n in ['DeclaredGeometry','DeclaredRoster','SourceRoleView'] else (
                support/'mapped-counts' if n in ['Acquire','SparseFile','FreshSource'] else prior)
            shutil.copyfile(group/f,dest)
        elif n in receipt['compiled']:
            shutil.copyfile(here/f,dest)
        assert sha(dest)==entry['sourceSHA'],n
        if n in parent and args.flat_parent:
            assert sha(args.flat_parent/f)==sha(dest),n
            for ext,h in entry['facets'].items():
                original=(args.flat_parent/f).with_suffix(ext)
                assert sha(original)==h,(n,ext)
                shutil.copyfile(original,dest.with_suffix(ext))
            built.add(n)
    if args.source_audit:
        print(f'{len(records)} distinct module sources match their frozen receipts')
        sys.exit(0)
    while pending:=set(records)-built:
        ready=sorted(n for n in pending if set(records[n]['direct'])<=built)
        assert ready,pending
        for n in ready:
            f=Path(*n.split('.')).with_suffix('.lean')
            run(sdk/'lean','-DwarningAsError=true','-o',str(f.with_suffix('.olean')),str(f))
            for ext,h in records[n]['facets'].items():
                assert sha((work/f).with_suffix(ext))==cold.get(n,{}).get(ext,h),(n,ext)
            built.add(n)
    for n,entry in records.items():
        f=Path(*n.split('.')).with_suffix('.lean')
        deps=[str(Path(d).relative_to(work).with_suffix('')).replace('/','.') for d in run(sdk/'lean','--deps',str(f)).splitlines()
              if not Path(d).is_relative_to(sdk.parent)]
        assert sorted(deps)==sorted(entry['direct']),(n,deps)
    template=(support/'declared-roster/audit.lean.in').read_text()
    for n,entry in receipt['compiled'].items():
        run(sdk/'leanchecker',n)
        (work/'Audit.lean').write_text(template.replace('IMPORTS','import '+n).replace('MODULES',json.dumps([n])))
        assert run(sdk/'lean','-DwarningAsError=true','Audit.lean')=='std3 declarations '+str(entry['std3Owned']),n
    for tag in ['z','zstd']:
        (work/tag).write_bytes(gzip.decompress((pool/'native-69805713e/fixtures'/(tag+'.gz')).read_bytes()))
    run(sys.executable,'-B',here/'aliases.py','z','.')
    for f,h in receipt['isolatedFiles'].items(): assert sha(work/f)==h
    assert run(sdk/'lean','--run','AddressCases.lean')==receipt['addressCases']
    for tag in args.cases:
        data=receipt['cases'][tag]
        assert sha(work/tag)==data['src']
        assert run(sdk/'lean','--run','RetentionCases.lean',tag)==data['message']
        assert sha(work/(tag+'.out'))==data['out']
        assert run(sdk/'lean','--run','NominalCase.lean',tag)==data['geometry']
        print(data['message'],flush=True)
    if args.native:
        run(sys.executable,'-B',here/'native_rebind.py',sdk,work,work,*([] if args.flat_parent else ['--cold-parent']),'--cases',*args.cases)
    print('source/facet bindings, kernel checks, owned axioms and selected cases verified',flush=True)
