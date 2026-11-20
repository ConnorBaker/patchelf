"""Actual ELF NEEDED byte requests, including counted files and Unicode countercontrols."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
from elf_roles import roles

p = argparse.ArgumentParser()
for key in ('arm','s390x','native','candidate','prior','upstream','work'):
    p.add_argument('--'+key,required=True,type=Path)
a = p.parse_args()
a.work.mkdir()
digest = lambda b: hashlib.sha256(b).hexdigest()
ff, utf8 = b'lib\xff.so', b'lib\xef\xbf\xbd.so'
raw_file = os.fsencode(a.work)+b'/argument-\xfe'
counted = ff+b'\x00tail-\xfd'
with open(raw_file,'wb') as out:
    out.write(counted)
plain_file = a.work/'plain-name'; plain_file.write_bytes(ff)
one = a.work/'one'; one.write_bytes(ff+b'\x00one')
two = a.work/'two'; two.write_bytes(ff+b'\x00two')
record = {'tools':{key:digest(getattr(a,key).read_bytes()) for key in ('candidate','prior','upstream')},'sources':{}}
checks = 0
for arch in ('arm','s390x','native'):
    original = getattr(a,arch).read_bytes()
    src = a.work/(arch+'-original.so'); src.write_bytes(original)
    prepared = a.work/(arch+'-prepared.so')
    subprocess.run([a.upstream,b'--add-needed',ff,b'--add-needed',utf8,b'--output',prepared,src],check=True,capture_output=True)
    prepared_bytes = prepared.read_bytes()
    cases = [
        ('add-raw',src,[b'--add-needed',ff],[ff],[],None,None,None),
        ('add-utf8',src,[b'--add-needed',utf8],[utf8],[],None,None,None),
        ('add-response',src,[b'--add-needed',b'@'+bytes(plain_file)],[ff],[],None,None,ff),
        ('add-counted',src,[b'--add-needed',b'@'+raw_file],[counted],[],None,None,counted),
        ('add-batch',src,[b'--add-needed',ff,b'--add-needed',b'libA.so',b'--add-needed',utf8,b'--add-needed',ff],[ff,b'libA.so',utf8,ff],[],None,None,None),
        ('add-two-counted',src,[b'--add-needed',b'@'+bytes(one),b'--add-needed',b'@'+bytes(two)],[one.read_bytes(),two.read_bytes()],[],None,None,None),
        ('remove-raw',prepared,[b'--remove-needed',ff],[],[ff],None,None,None),
        ('remove-utf8',prepared,[b'--remove-needed',utf8],[],[utf8],None,None,None),
        ('remove-response',prepared,[b'--remove-needed',b'@'+bytes(plain_file)],[],[ff],None,None,None),
        ('remove-counted-noop',prepared,[b'--remove-needed',b'@'+raw_file],[],[counted],None,None,None),
        ('remove-both',prepared,[b'--remove-needed',ff,b'--remove-needed',utf8],[],[ff,utf8],None,None,None),
        ('compound-add',src,[b'--set-soname',b'lib\xfe.so',b'--set-rpath',b'/lib/\xfd',b'--add-needed',ff,b'--add-needed',utf8],[ff,utf8],[],b'lib\xfe.so',b'/lib/\xfd',None),
        ('compound-remove-stored',prepared,[b'--set-soname',b'libz.so.1',b'--remove-needed',ff],[],[ff],b'libz.so.1',None,None),
        ('rw-pool-profile',prepared,[b'--set-soname',b'lib\xfe.so',b'--remove-needed',ff],[],[ff],b'lib\xfe.so',None,None),
        ('missing-response',src,[b'--add-needed',b'@'+raw_file+b'-absent'],[],[],None,None,None),
        ('unmatched-remove-noop',src,[b'--remove-needed',ff],[],[ff],None,None,None)]
    entry = {'original_sha256':digest(original),'prepared_sha256':digest(prepared_bytes),'cases':{}}
    record['sources'][arch] = entry
    for label,input_path,args,added,removed,name,path,payload in cases:
        source = input_path.read_bytes(); before = roles(source)
        outputs = {}
        for tool in ('upstream','candidate'):
            out = a.work/(arch+'-'+label+'-'+tool+'.so'); out.write_bytes(b'sentinel')
            proc = subprocess.run([getattr(a,tool),*args,b'--output',out,input_path],capture_output=True)
            data = out.read_bytes()
            assert input_path.read_bytes() == source
            result = {'status':proc.returncode,'stderr':proc.stderr.decode(errors='backslashreplace').replace(str(a.work),'<work>'),'sha256':digest(data)}
            if label == 'rw-pool-profile' and arch != 'native' and tool == 'candidate':
                prior_out = a.work/(arch+'-profile-prior.so'); prior_out.write_bytes(b'sentinel')
                prior = subprocess.run([a.prior,*args,b'--output',prior_out,input_path],capture_output=True)
                assert proc.returncode != 0 and data == b'sentinel'
                assert prior.returncode == proc.returncode and prior.stderr == proc.stderr
                assert prior_out.read_bytes() == b'sentinel'
                result['known_prior_profile_refusal'] = True
                result['prior_status'] = prior.returncode
            elif label == 'missing-response':
                assert proc.returncode != 0 and data == b'sentinel'
            else:
                assert proc.returncode == 0,(arch,label,tool,proc.stderr)
                after = roles(data)
                for key in before:
                    old = [(t,bytes.fromhex(v)) for t,v in before[key]]
                    fresh = [(t,bytes.fromhex(v)) for t,v in after[key]]
                    wanted = [x.split(b'\x00')[0] for x in sorted(set(added))]+[v for t,v in old if t==1 and v not in removed]
                    assert [v for t,v in fresh if t==1] == wanted,(arch,label,tool,key,fresh,wanted)
                    if name is not None:
                        assert [v for t,v in fresh if t==14][-1:] == [name]
                    if path is not None:
                        assert [(t,v) for t,v in fresh if t in (15,29)] == [(29,path)]
                    skipped = {1}|({14} if name is not None else set())|({15,29} if path is not None else set())
                    assert [r for r in fresh if r[0] not in skipped] == [r for r in old if r[0] not in skipped]
                if label in ('remove-counted-noop','unmatched-remove-noop'):
                    assert data == source
                if payload is not None:
                    assert payload+b'\x00' in data
                result['roles'] = after
            outputs[tool] = result
            checks += 1
        entry['cases'][label] = {'args_hex':[arg.hex() for arg in args],'source_sha256':digest(source),'tools':outputs}
result = {'case_count':sum(len(x['cases']) for x in record['sources'].values()),'editor_invocations':checks,**record}
(a.work/'results.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'cases':result['case_count'],'calls':checks,'report':str(a.work/'results.json')}))
