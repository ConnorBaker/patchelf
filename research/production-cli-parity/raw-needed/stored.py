"""Stored-name reuse, repeated occurrences and counted-tail requests on real packages."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
from elf_roles import roles

p = argparse.ArgumentParser()
for key in ('arm','s390x','native','candidate','prior','upstream','work'):
    p.add_argument('--'+key,required=True,type=Path)
a = p.parse_args(); a.work.mkdir()
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
ff, utf8 = b'lib\xff.so', b'lib\xef\xbf\xbd.so'
one, two = a.work/'one', a.work/'two'
one.write_bytes(ff+b'\x00one'); two.write_bytes(ff+b'\x00two')
records = []
for arch in ('arm','s390x','native'):
    original = getattr(a,arch)
    prepared = a.work/(arch+'-prepared.so')
    subprocess.run([a.upstream,b'--add-needed',ff,b'--add-needed',utf8,b'--output',prepared,original],check=True,capture_output=True)
    repeated = a.work/(arch+'-repeated.so')
    subprocess.run([a.upstream,b'--add-needed',ff,b'--output',repeated,prepared],check=True,capture_output=True)
    cases = [
        ('stored-add',prepared,[b'--add-needed',ff],[ff],[],[]),
        ('stored-repeat-request',prepared,[b'--add-needed',ff,b'--add-needed',ff],[ff,ff],[],[]),
        ('stored-two',prepared,[b'--add-needed',ff,b'--add-needed',utf8],[ff,utf8],[],[]),
        ('stored-empty',prepared,[b'--add-needed',b''],[b''],[],[]),
        ('stored-swap-raw',prepared,[b'--remove-needed',ff,b'--add-needed',ff],[ff],[ff],[]),
        ('stored-swap-utf8',prepared,[b'--remove-needed',utf8,b'--add-needed',utf8],[utf8],[utf8],[]),
        ('remove-repeated-source',repeated,[b'--remove-needed',ff],[],[ff],[]),
        ('absent-noop',prepared,[b'--remove-needed',b'lib\xfe.so'],[],[b'lib\xfe.so'],[]),
        ('counted-remove-one',prepared,[b'--remove-needed',b'@'+bytes(one)],[],[one.read_bytes()],[]),
        ('counted-remove-two',prepared,[b'--remove-needed',b'@'+bytes(two)],[],[two.read_bytes()],[]),
        ('counted-add-distinct',original,[b'--add-needed',b'@'+bytes(one),b'--add-needed',b'@'+bytes(two)],[one.read_bytes(),two.read_bytes()],[],[one.read_bytes(),two.read_bytes()]),
        ('counted-add-same',original,[b'--add-needed',b'@'+bytes(one),b'--add-needed',b'@'+bytes(one)],[one.read_bytes(),one.read_bytes()],[],[one.read_bytes()])]
    for label,src,args,added,removed,payloads in cases:
        before_hash = sha(src); before = roles(src.read_bytes()); observations = {}
        for tool in ('upstream','candidate'):
            output = a.work/(arch+'-'+label+'-'+tool+'.so')
            proc = subprocess.run([getattr(a,tool),b'--print-needed',*args,b'--output',output,src],capture_output=True)
            assert proc.returncode == 0,(arch,label,tool,proc.stderr)
            assert sha(src) == before_hash
            after = roles(output.read_bytes())
            expected_stdout = b''.join(bytes.fromhex(name)+b'\n' for tag,name in before['section'] if tag==1)
            assert proc.stdout == expected_stdout,(arch,label,tool,proc.stdout,expected_stdout)
            for role,rows in before.items():
                expected = [[1,x.split(b'\x00')[0].hex()] for x in sorted(set(added))]+[r for r in rows if r[0]==1 and bytes.fromhex(r[1]) not in removed]
                assert [r for r in after[role] if r[0]==1] == expected,(arch,label,tool,role,after,expected)
                assert [r for r in after[role] if r[0]!=1] == [r for r in rows if r[0]!=1]
            for payload in payloads: assert payload+b'\x00' in output.read_bytes()
            if label in ('absent-noop','counted-remove-one','counted-remove-two'):
                assert output.read_bytes() == src.read_bytes()
            observations[tool] = {'output_sha256':sha(output),'stdout_hex':proc.stdout.hex(),'roles':after}
        row = {'arch':arch,'label':label,'source_sha256':before_hash,'args_hex':[x.hex() for x in args],'tools':observations}
        if label == 'stored-swap-raw' and arch != 'native':
            output = a.work/(arch+'-prior-refusal.so'); output.write_bytes(b'sentinel')
            prior = subprocess.run([a.prior,b'--print-needed',*args,b'--output',output,src],capture_output=True)
            assert prior.returncode != 0 and output.read_bytes() == b'sentinel'
            row['prior'] = {'status':prior.returncode,'stderr':prior.stderr.decode(errors='backslashreplace'),'stdout_hex':prior.stdout.hex()}
        records.append(row)
result = {'source_hashes':{key:sha(getattr(a,key)) for key in ('arm','s390x','native')},
          'tool_hashes':{key:sha(getattr(a,key)) for key in ('candidate','prior','upstream')},
          'case_count':len(records),'paired_edits':2*len(records),'cases':records}
(a.work/'results.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'cases':len(records),'paired_edits':2*len(records),'report':str(a.work/'results.json')}))
