"""Compare the qualified footprint with the frozen ordinary command outputs and loader reads."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

p = argparse.ArgumentParser(description=__doc__)
for key in ('results', 'nix', 'aliases', 'marked', 'outputs', 'out'):
    p.add_argument('--'+key, required=True, type=Path)
a = p.parse_args()
suite = json.loads(a.results.read_text())
symbol = '_ZN3nix24S3BinaryCacheStoreConfig3docB5cxx11Ev'
elf = subprocess.check_output(['readelf','-lW',a.nix/'cli/source'],text=True)
loader = Path(re.search(r'program interpreter: ([^\]]+)',elf).group(1))
abi = [loader,'--library-path',loader.parent,a.nix/'probe']
rows = []
for c in suite:
    key = c['case']
    match = re.match(r'public runFlags slot (\d+)\+(\d+), cap (\d+)', c['stdout'])
    if not match:
        continue
    pos, width, cap = map(int,match.groups())
    if key in ('cli','lib'):
        src = a.nix/key/'source'
    elif key == 'marked':
        src = a.marked
    else:
        src = a.aliases/key/'original'
    request = (a.nix/('cli' if key in ('cli','marked') else 'lib')/'request').read_bytes()
    data = src.read_bytes()
    assert hashlib.sha256(data).hexdigest() == c['source_sha256']
    assert hashlib.sha256(request).hexdigest() == c['request_sha256']
    expected = bytearray(data)
    assert len(request) <= cap < width and pos+width <= len(data)
    expected[pos:pos+cap] = b'X'*cap
    expected[pos:pos+len(request)+1] = request+b'\0'
    output = a.outputs/key/('nix' if key=='marked' else 'joint')
    actual = output.read_bytes()
    assert actual == expected, key
    obs = {'case':key,'output_sha256':hashlib.sha256(actual).hexdigest(),
           'slot_pos':pos,'slot_len':width,'cap':cap,'size':len(actual)}
    if key in ('equal-before','gap','nul'):
        original = subprocess.check_output([*abi,src,symbol],text=True).strip()
        edited = subprocess.check_output([*abi,output,symbol],text=True).strip()
        assert original == edited == {'equal-before':'58','gap':'98','nul':'0'}[key]
        if key == 'gap':
            assert cap == 587 and width == 589
        obs.update(object_source=original,object_output=edited)
    if key == 'marked':
        assert data[852] == actual[852] == 165
        obs['preserved_byte_852'] = actual[852]
    rows.append(obs)
a.out.write_text(json.dumps(rows,indent=2)+'\n')
