import os,subprocess,struct,runpy,sys
from pathlib import Path
repo,work,editor=map(Path,sys.argv[1:4])
pub=repo/'research/compact-editor/shared-path-inventory/fitting-private/acquisition/publication'
fixture=runpy.run_path(str(pub/'query-locality/package.py'))
fit=fixture['fit'];work.mkdir();list(fixture['sources'](work))
raw=bytearray((work/'bound.so').read_bytes())
_,ss=fit.sections(raw);pool,sym=ss['.dynstr'],ss['.symtab']
pos=raw.index(fit.OLD.encode()+b'\0',pool[4],pool[4]+pool[5]);at=pos+8
struct.pack_into('<I',raw,sym[4]+24,at-pool[4])
src=work/'shared.so';src.write_bytes(raw);out=work/'actual.so';pred=work/'expected.so'
assert fit.guest(src)==(17,36)
env=os.environ|dict(FIT_ELF=str(src),FIT_PATH='$ORIGIN',FIT_RESULT=str(pred))
got=subprocess.run(['lake','env','lean',pub/'source-case/Probe.lean'],cwd=editor/'proofs',env=env,check=True,capture_output=True,text=True)
assert 'qualified' in got.stdout,got
cmd=editor/'.lake/build/bin/patchelf'
for peek in ([],['--print-rpath']):
    out.write_bytes(src.read_bytes())
    result=subprocess.run([cmd,*peek,'--set-rpath','$ORIGIN',out],check=True,capture_output=True)
    assert result.stdout==(fit.OLD.encode()+b'\n' if peek else b'')
    b=out.read_bytes();assert b==pred.read_bytes() and fit.guest(out)==(29,36)
    assert b[pos:at]==b'$ORIGIN\0' and b[at:pos+len(fit.OLD)+1]==raw[at:pos+len(fit.OLD)+1]
print(pos,at,pos+len(fit.OLD)+1,repr(raw[pos:pos+len(fit.OLD)+1]),repr(b[pos:pos+len(fit.OLD)+1]),fit.guest(src),fit.guest(out))
