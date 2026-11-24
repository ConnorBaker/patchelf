"""Compare original bytes, actual ordinary in-place edits and real versioned loader results."""
from pathlib import Path
import hashlib,importlib.util,json,os,shutil,subprocess as sp,sys
p,tool,root=(Path(s).resolve() for s in sys.argv[1:])
spec=importlib.util.spec_from_file_location('names',p); mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
root.mkdir()
rows=[]
env={k:v for k,v in os.environ.items() if k not in ('PATCHELF_DEBUG','LD_PRELOAD','LD_LIBRARY_PATH')}
sha=lambda path:hashlib.sha256(path.read_bytes()).hexdigest()
for mode in ['mirror','dynamic','version','all','fixed']:
    src=mod.build(root,mode)
    actual=src.with_name('actual.so');shutil.copy2(src,actual)
    before=mod.process(src);assert before[0]==17
    x=sp.run([tool,'--replace-needed',mod.old,mod.new,actual],capture_output=True,env=env)
    after=mod.process(actual);status=actual.stat()
    assert (x.returncode==0)==(mode!='fixed')
    if x.returncode:assert actual.read_bytes()==src.read_bytes() and after==before
    else:assert after[0]==53 and after[1:]==before[1:] and actual.read_bytes()!=src.read_bytes()
    rows.append(dict(mode=mode,source=sha(src),published=sha(actual),status=x.returncode,stderr=x.stderr.decode(),
      source_consumers=before,published_consumers=after,original_rows=mod.decode(src)[1],published_rows=mod.decode(actual)[1]))
(root.parent/'inplace.json').write_text(json.dumps(rows,indent=2)+'\n')
