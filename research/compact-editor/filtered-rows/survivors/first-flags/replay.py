"""Replay a versioned package across removal and first NODEFLIB publication."""
import hashlib, json, os, platform, shutil, stat, struct, subprocess, sys
from pathlib import Path

root, cpp, previous, joined = map(lambda s: Path(s).resolve(), sys.argv[1:])
root.mkdir(parents=True, exist_ok=False)
os.chdir(root)
env = dict(os.environ)
for name in ('LD_LIBRARY_PATH', 'LD_PRELOAD', 'LD_AUDIT', 'PATCHELF_DEBUG'):
    env.pop(name, None)
env['LC_ALL'] = 'C'

def run(args, check=True):
    p = subprocess.run(args, env=env, capture_output=True, text=True, check=False)
    if check and p.returncode:
        raise RuntimeError((args,p.returncode,p.stderr))
    return dict(rc=p.returncode, stdout=p.stdout, stderr=p.stderr)

sha = lambda data: hashlib.sha256(data).hexdigest()
cc = os.environ.get('CC','cc')
stamp = 1111111111000000000
DROP, KEEP, Z = 'libdiscard.so.1','libanswer.so.1','libz.so.1'
base = Path('build'); (base/'bin').mkdir(parents=True); (base/'lib').mkdir()
os.chdir(base)
Path('answer.c').write_text('int answer(void) { return 73; }\n')
Path('unused.c').write_text('int packaging_marker(void) { return 5; }\n')
Path('engine.c').write_text('extern int answer(void); extern const char *zlibVersion(void);\nint result(void) { return answer() + (zlibVersion()[0] == \'1\'); }\n')
Path('load.c').write_text('''#include <dlfcn.h>
#include <stdio.h>
int main(int argc, char **argv) {
  if (argc != 2) return 2;
  void *lib = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
  if (!lib) { fprintf(stderr, "%s\\n", dlerror()); return 3; }
  int (*result)(void) = dlsym(lib, "result");
  if (!result) return 4;
  printf("%d\\n", result());
  return 0;
}
''')
for version,output in [('ANSWER_1','lib/'+KEEP),('ANSWER_2','other.so')]:
    Path('answer.map').write_text(version+' { global: answer; local: *; };\n')
    run([cc,'-fuse-ld=bfd','-shared','-fPIC','-nostdlib','-Wl,-soname,'+KEEP,'-Wl,--version-script,answer.map','answer.c','-o',output])
run([cc,'-fuse-ld=bfd','-shared','-fPIC','-nostdlib','-Wl,-soname,'+DROP,'unused.c','-o','lib/'+DROP])
run([cc,'-fuse-ld=bfd','-shared','-fPIC','-nostdlib','engine.c','-Wl,--no-as-needed','-Wl,-rpath,$ORIGIN/../lib','-Llib','-l:'+DROP,'-l:'+KEEP,'-lz','-o','bin/engine.so'])
run([cc,'load.c','-ldl','-o','load'])
sysz=Path(run([cc,'-print-file-name='+Z])['stdout'].strip()).resolve(); assert sysz.is_file()
os.chdir(root)
original=(base/'bin/engine.so').read_bytes()

def directory(data):
    assert data[:6]==b'\x7fELF\x02\x01'
    word=lambda fmt,i:struct.unpack_from('<'+fmt,data,i)[0]
    ph,sh=word('Q',32),word('Q',40)
    ps,pn,ss,sn,si=struct.unpack_from('<HHHHH',data,54)
    dyn=[(word('Q',s+8),word('Q',s+32)) for s in range(ph,ph+ps*pn,ps) if word('I',s)==2]
    names=word('Q',sh+si*ss+24)
    section=[(word('Q',s+24),word('Q',s+32)) for s in range(sh,sh+ss*sn,ss) if word('I',s+4)==6 and data[names+word('I',s):].split(b'\0',1)[0]==b'.dynamic']
    assert len(dyn)==1 and dyn==section
    return dyn[0]

pos,size=directory(original)

def view(path):
    data=path.read_bytes(); d=run(['readelf','-dW',path])['stdout']; v=run(['readelf','-VW',path])['stdout']
    needed=[l.rsplit('[',1)[1].split(']',1)[0] for l in d.splitlines() if '(NEEDED)' in l]
    flags=[l.rsplit('Flags:',1)[1].strip() for l in d.splitlines() if '(FLAGS_1)' in l]
    assert 'File: '+KEEP in v and 'Name: ANSWER_1' in v
    return dict(sha256=sha(data),size=len(data),original_dynamic=sha(data[pos:pos+size]),active_dynamic=directory(data),needed=needed,flags=flags,
                mode=stat.S_IMODE(path.stat().st_mode),mtime_changed=path.stat().st_mtime_ns!=stamp)

# The driver is a new process each time and only directly links libc and libdl where required.
shutil.copytree(base/'bin',Path('stage')/'bin'); shutil.copytree(base/'lib',Path('stage')/'lib'); Path('stage').rename('relocated')
lib=Path('relocated/lib'); file=Path('relocated/bin/engine.so'); loader=base/'load'
def load(): return run([loader,file],False)
def consumers(v):
    initial=load(); shutil.copy2(sysz,lib/Z); private=load()
    (lib/DROP).rename(lib/'absent-discard'); discard=load(); (lib/'absent-discard').rename(lib/DROP)
    (lib/KEEP).rename(lib/'absent-answer'); missing=load(); shutil.copy2(base/'other.so',lib/KEEP); wrong=load()
    (lib/'absent-answer').replace(lib/KEEP); (lib/Z).unlink()
    assert private['stdout']=='74\n' and private['rc']==0
    assert (initial['rc']==0)==(not v['flags']) and (not initial['rc'] or Z in initial['stderr'])
    assert (discard['rc']==0)==(DROP not in v['needed']) and (not discard['rc'] or DROP in discard['stderr'])
    assert missing['rc']==wrong['rc']==3 and KEEP in missing['stderr'] and 'ANSWER_1' in wrong['stderr']
    return dict(default_z=initial,explicit_z=private,withdraw_discard=discard,withdraw_answer=missing,wrong_version=wrong)

def reset():
    file.write_bytes(original);file.chmod(0o751);os.utime(file,ns=(stamp,stamp))
reset(); start=view(file); assert start['needed']==[DROP,KEEP,Z] and not start['flags']; old=consumers(start)
remove=['--remove-needed',DROP]; flags=['--no-default-lib']; keep=['--no-clobber-old-sections']; show=['--print-needed']
workflows={'both':[remove+flags],'both_requested_reverse':[flags+remove],'print_both':[show+flags+remove],
    'keep_print_both':[keep+show+remove+flags],'forward':[show+remove,flags],'reverse':[show+flags,remove],
    'keep_forward':[show+remove,keep+flags],'keep_reverse':[keep+show+flags,remove]}
results={}
for tool,exe in [('upstream',cpp),('previous',previous),('joined',joined)]:
    result={}
    for key,argvs in workflows.items():
        reset(); steps=[]
        for argv in argvs:
            before=view(file);p=run([exe,*argv,file],False); after=view(file)
            steps.append(dict(argv=argv,process=p,before=before,after=after))
            if p['rc']:
                assert before==after
                break
        result[key]=dict(steps=steps,final=after,consumers=consumers(after))
    reset(); dest=file.with_name('published.so'); dest.write_bytes(b'sentinel-output');dest.chmod(0o640);os.utime(dest,ns=(stamp,stamp))
    p=run([exe,*keep,*show,*remove,*flags,'--output',dest,file],False)
    assert view(file)==start
    result['explicit_output']=dict(process=p,sha256=sha(dest.read_bytes()),mode=stat.S_IMODE(dest.stat().st_mode),mtime_changed=dest.stat().st_mtime_ns!=stamp)
    if p['rc']: assert dest.read_bytes()==b'sentinel-output' and dest.stat().st_mtime_ns==stamp
    else: assert view(dest)['needed']==[KEEP,Z] and view(dest)['flags']==['NODEFLIB']
    result['reference_input_unchanged']=True; results[tool]=result
for tool,r in results.items():
    for k in ['both','both_requested_reverse','print_both','forward','reverse']:
        v=r[k]['final'];assert all(s['process']['rc']==0 for s in r[k]['steps']) and v['needed']==[KEEP,Z] and v['flags']==['NODEFLIB'] and v['mtime_changed'] and v['mode']==0o751
    assert r['both']['final']==r['print_both']['final']==r['both_requested_reverse']['final']
    assert r['print_both']['steps'][0]['process']['stdout']=='\n'.join([DROP,KEEP,Z])+'\n'
    assert r['keep_print_both']['steps'][0]['process']['rc']==(0 if tool=='upstream' else 1)
    for k in ['keep_forward','keep_reverse']:
        assert all(s['process']['rc']==0 for s in r[k]['steps'])==(tool!='previous')
    if tool!='previous':
        assert r['keep_forward']['final']['original_dynamic']==r['forward']['steps'][0]['after']['original_dynamic']!=start['original_dynamic']
        assert r['keep_reverse']['final']['original_dynamic']==start['original_dynamic']
if results['upstream']['keep_print_both']['final']['original_dynamic']!=results['upstream']['keep_forward']['final']['original_dynamic']:raise AssertionError('upstream flagged phase order')
print(json.dumps(dict(machine=platform.machine(),linker=run(['ld.bfd','--version'])['stdout'].splitlines()[0],compiler=run([cc,'--version'])['stdout'].splitlines()[0],sdk_candidates={k:sha(p.read_bytes()) for k,p in [('joined',joined),('previous',previous),('upstream',cpp)]},initial=start,unmodified=old,retained_version='libanswer.so.1:ANSWER_1',zlib=sha(sysz.read_bytes()),results=results),indent=2))
