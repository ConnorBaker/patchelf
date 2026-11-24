"""Recompute the cache-use distinctions from the raw file-open and loader traces."""
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys
import tarfile

def verify(folder):
    receipt=json.loads((folder/'results.json').read_bytes())
    report=folder/'observations.json.gz'
    logs=folder/'traces.tar.gz'
    assert sha256(report.read_bytes()).hexdigest()==receipt['observations']
    assert sha256(logs.read_bytes()).hexdigest()==receipt['traces']
    obs=json.loads(gzip.decompress(report.read_bytes()))
    cases={r['case']:r for r in obs['results']}
    assert len(cases)==36 and obs['inputs']==receipt['inputs']
    images={(i['mode'],i['writer']):i for i in obs['images']}
    with tarfile.open(logs) as bundle:
        assert len(bundle.getnames())==72
        for mode in ('exact','hint','mixed'):
            assert images[mode,'no-note']['note_hex'] is None
            assert images[mode,'upstream']['note_hex']==images[mode,'lean']['note_hex']
            for writer in ('no-note','upstream','lean'):
                for loader in ('stock','proposed'):
                    for env in ('normal','override'):
                        key='-'.join([mode,writer,loader,env])
                        row=cases[key]; first=images[mode,writer]['first'].encode()
                        debug=bundle.extractfile(key+'.debug').read()
                        trace=bundle.extractfile(key+'.strace').read()
                        assert sha256(debug).hexdigest()==row['debug_sha256']
                        assert sha256(trace).hexdigest()==row['trace_sha256']
                        probes=[s.decode() for s in trace.splitlines() if first in s and b'libz.so.1' in s]
                        accept=loader=='proposed' and writer!='no-note' and mode!='mixed' and env=='normal'
                        assert probes==row['probes'] and bool(probes)==(env=='normal' and not accept)
                        assert (b'trying cached file=' in debug)==row['exact_debug']==(accept and mode=='exact')
                        assert row['passed'] and row['returncode']==0
                        assert row['selected']['value']==('1.3.2' if env=='normal' else 'fixture-override-271')
                        assert row['selected']['provider'].endswith('/lib/libz.so.1' if env=='normal' else '/override/libz.so.1')
    print('Verified 36 observations and 72 bound logs for',receipt['product'])

if __name__=='__main__':
    verify(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent)
