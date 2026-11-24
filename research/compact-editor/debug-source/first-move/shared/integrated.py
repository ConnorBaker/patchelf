"""Compare the integrated program against the literal 703 predecessor and upstream glibc packages."""
import contextlib,hashlib,importlib.util,io,json,os,shutil,subprocess,sys,tarfile,tempfile
from pathlib import Path
H=Path(__file__).resolve().parent
CUT=H.parents[1]/'stopped-view/source-cut'
REPO=Path(subprocess.check_output(['git','-C',H,'rev-parse','--show-toplevel'],text=True).strip())
OLD='70333467d10fb93de6a7c44b5224e742ad4e18c4'
NEW='893699da6315bca3a80541d4666bdade053f5b90'
CPP='2b4b49d36b62690860414dd127f567be4f1f3208'
def module(name,path):
 spec=importlib.util.spec_from_file_location(name,path);mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod);return mod
def git(rev,path):return subprocess.check_output(['git','-C',REPO,'show',rev+':'+path])
def run(*cmd,cwd,env=None):
 p=subprocess.run(cmd,cwd=cwd,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=env)
 if p.returncode:raise RuntimeError(f'{cmd}\n{p.stdout}')
 return p.stdout
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def create(work,tag,rev):
 root=work/tag;root.mkdir()
 data=subprocess.check_output(['git','-C',REPO,'archive',rev,'editor'])
 with tarfile.open(fileobj=io.BytesIO(data)) as ar:ar.extractall(root,filter='data')
 ed=root/'editor';b=REPO/'editor/proofs/.lake/packages/batteries'
 if b.exists():
  assert run('git','rev-parse','HEAD',cwd=b).strip()=='4af7237d146261353907b06a01b6f3fc06cfa067'
  (ed/'proofs/.lake/packages').mkdir(parents=True);(ed/'proofs/.lake/packages/batteries').symlink_to(b)
 run('lake','build','patchelf',cwd=ed);run('lake','-d','proofs','build',cwd=ed)
def proof(work,tag):
 L=work/(tag+'-law');L.mkdir(exist_ok=True);ed=work/tag/'editor';stock=tag=='prior'
 env=dict(os.environ,LEAN_PATH=str(L)+':'+run('lake','-d','proofs','env','printenv','LEAN_PATH',cwd=ed).strip())
 def strict(m):return run('lean','-DwarningAsError=true','-o',m+'.olean',m+'.lean',cwd=L,env=env)
 def add(m,p):shutil.copyfile(p,L/(m+'.lean'));return strict(m)
 old=git(OLD,'editor/Editor/Dynamic.lean').decode()
 # Reuse the previously kernel-checked extraction syntax. This predecessor
 # precedes firstNumeric, and uses the first-row conditional in updateFlags directly.
 earlier=module('original_extract',H/'archived.py')
 earlier.generate(REPO,L/'Archived.lean')
 model=(L/'Archived.lean').read_text().split('namespace Archived')[0].replace('finalWriteAccess ','')
 ranges=[('def checkedDebug ','theorem debug_present '),('private def moveTable ','def updateFlags '),
         ('def updateFlags ','theorem noDefaultLib_reads'),('private def prependBody ','private def Image.keptOperands '),
         ('def prependChecked ','def prependNames ')]
 body='\n'.join(old[old.index(a):old.index(b,old.index(a))].replace('private def ','def ',1) for a,b in ranges)
 for k in ('dynamic','ps','ss','metadata','placementReads','has','active','pool','strtab','load','references','keptOperands'):
  body=body.replace('v.'+k,'(Image.'+k+' v)')
 body=body.replace('fresh.references','(Image.references fresh)').replace('fresh.keptOperands','(Image.keptOperands fresh)')
 (L/'Archived.lean').write_text(model+'namespace Archived\nprivate abbrev E := Except String\n'+body+'\nend Archived\n')
 strict('Archived')
 before=git(OLD,'editor/proofs/Audit.lean').decode()
 sys.path.insert(0,str(CUT));cut=module('prior_ledger',CUT/'replay.py')
 def ledger(src,mod):
  cut.ledger(src,mod,L/'Ledger.lean')
  return hashlib.sha256(run('lean','Ledger.lean',cwd=L,env=env).encode()).hexdigest()
 if stock:
  ident=(H/'Identical.lean').read_text().replace('theorem first : Archived.firstNumeric = firstNumeric := rfl','theorem debug : Archived.addDebug = addDebug := rfl')
  (L/'Identical.lean').write_text(ident);strict('Identical')
  (L/'Joint.lean').write_text('import Audit\nimport Identical\n')
  digest=ledger(before,'Audit');assert digest==cut.ORIGINAL
 else:
  for m in ('Window','Source','Readback'):add(m,H/(m+'.lean'))
  (L/'Admission.lean').write_text((H/'Admission.lean').read_text().replace('firstNumeric,Archived.firstNumeric','firstNumeric'))
  strict('Admission');add('FirstDebug',H.parent/'FirstDebug.lean');add('Previous',H.parent/'Previous.lean')
  add('Migration',CUT/'Migration.lean')
  (L/'LegacyAudit.lean').write_text('import Migration\n'+before);strict('LegacyAudit')
  digest=ledger((ed/'proofs/Audit.lean').read_text(),'Audit');assert digest==cut.CUT
  assert ledger(before,'LegacyAudit')==cut.ORIGINAL
  (L/'Joint.lean').write_text('import Audit\nimport Source\nimport LegacyAudit\nimport Previous\nimport Admission\n'
    'open Editor Header Dynamic in\nexample (s) : Archived.addDebug s = FirstNumeric.previous s := rfl\n'
    '#print axioms OriginalAdmission.published\n#print axioms LoadWindow.source\n#print axioms FirstNumeric.prior\n')
 strict('Joint');run('leanchecker','--fresh','Joint',cwd=L,env=env)
 print(json.dumps({'graph':tag,'native':sha(ed/'.lake/build/bin/patchelf'),'33types':digest,'fresh':True}),flush=True)
 return env
def packages(work,env):
 ed=work/'subject/editor';old=work/'prior/editor/.lake/build/bin/patchelf';new=ed/'.lake/build/bin/patchelf'
 ref=work/'ref';ref.mkdir(exist_ok=True)
 for f in ['patchelf.cc','patchelf.h','elf.h']:(ref/f).write_bytes(git(CPP,'src/'+f))
 run('c++','-std=c++17','-O0','-D_FILE_OFFSET_BITS=64','patchelf.cc','-o','patchelf',cwd=ref)
 sys.path[:0]=[str(H.parent),str(ed/'tests')]
 probe=module('native_flags',H/'probe.py');edge=module('native_edges',H/'edges.py');main=module('native_main',H/'main.py')
 entries=[('reference',ref/'patchelf'),('joined',old),('candidate',new)]
 case=work/'cases';case.mkdir(exist_ok=True)
 def lines(fn,*args):
  s=io.StringIO()
  with contextlib.redirect_stdout(s):fn(*args)
  return s.getvalue().splitlines()
 flags=lines(probe.probe,case,entries)
 active=[ln for ln in flags if ' candidate ' in ln]
 assert len(active)==16 and all('refused' not in ln and ln.endswith(' 1') for ln in active)
 assert all((' fixed ' if 'existing' in ln else ' moved ') in ln for ln in active)
 for line in active:
  label=line.split()[0]
  assert line.endswith(f" {0 if label.endswith('debug') else -1} {int(label.startswith('norelro'))} 1"),line
 observations=lines(edge.trial,case,entries)
 wanted=[ln for ln in observations if ' candidate ' in ln and ("['--add-needed'" in ln or "['--set-soname'" in ln)]
 assert len(wanted)==24 and all('refused' not in ln and 'names [' in ln for ln in wanted)
 previous=[ln for ln in observations if ' joined ' in ln and ("['--add-needed'" in ln or "['--set-soname'" in ln)]
 assert len(previous)==24 and all('refused' not in ln for ln in previous)
 exact=[ln for ln in wanted if ln.startswith('whole-prefix.so ')]
 assert len(exact)==6 and all(ln.endswith('sameFile True') for ln in exact)
 keptFlags=[ln for ln in observations if ln.startswith('whole-prefix.so candidate') and "['--no-default-lib']" in ln]
 assert len(keptFlags)==2 and all(ln.endswith('sameFile True') for ln in keptFlags)
 raw=case/'package/whole-prefix.so';equal=[]
 for kept in [False,True]:
  for argv in [['--add-needed','provider.so'],['--set-soname','libdemo.so'],['--add-needed','provider.so','--no-default-lib'],['--no-default-lib']]:
   out=[]
   for tool in [old,new]:
    dst=case/'package/paired-out'
    run(tool,*(['--no-clobber-old-sections'] if kept else []),*argv,'--output',dst,raw,cwd=work)
    out.append(dst.read_bytes())
   assert out[0]==out[1];equal.append(dict(keep=kept,argv=argv,bytes=len(out[0]),sha256=hashlib.sha256(out[0]).hexdigest()))
 pies=work/'pies';pies.mkdir(exist_ok=True);runs=lines(main.compare,pies,entries)
 prior=[ln for ln in runs if ' joined ' in ln];after=[ln for ln in runs if ' candidate ' in ln]
 assert len(prior)==len(after)==12 and all('refused' in ln for ln in prior) and all('refused' not in ln for ln in after)
 for line in after:
  assert line.endswith(f" extra{int('--add-needed' in line)} 1 {int(line.startswith('norelro'))} 1"),line
 env.update(PYTHONDONTWRITEBYTECODE='1')
 views=[]
 for fn,tag in [('relro-first-none.so','flag'),('relro-first-debug.so','flag'),('file-before.so','flag'),('relro-first-none.so','debug')]:
  src=case/'package'/fn;out=case/'package/readback'
  run(new,'--no-default-lib' if tag=='flag' else '--add-debug-tag','--output',out,src,cwd=work)
  result=run('lean','--run',work/'subject-law/Readback.lean',src,out,tag,cwd=work,env=env).strip()
  assert '9 ordered rows' in result and '65536' in result;views.append((fn,tag,result))
 import comparison,debug_permissions
 debug_permissions.check(ref/'patchelf',new,work,comparison.run)
 print(json.dumps({'flags':active,'first_flags_reference_and_prior':[ln for ln in flags if '-first-' in ln and (' reference 0 ' in ln or ' joined 0 ' in ln)],'cpp_source':CPP,'cpp_native':sha(ref/'patchelf'),'old_name_successes':len(previous),'new_name_successes':len(wanted),
   'source_sha256':sha(raw),'byte_identical_fallbacks':equal,'prior_pie_refusals':len(prior),'published_pies':after,'source_readback':views,
   'maintained':'debug_permissions and strengthened first DEBUG DSO/main control passed'},indent=2),flush=True)
def check(work,materialize=True):
 if materialize:
  for label,rev in [('prior',OLD),('subject',NEW)]:create(work,label,rev)
 proof(work,'prior');env=proof(work,'subject');packages(work,env)
if __name__=='__main__':
 with tempfile.TemporaryDirectory(prefix='patchelf-893-sources-') as tmp:check(Path(tmp))
