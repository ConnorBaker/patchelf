"""Check the matched product outputs, including the original eight-byte refusal sentinel."""
from pathlib import Path
import collections,gzip,hashlib,json,os,subprocess as sp,sys,tempfile
d=Path(sys.argv[1]).resolve();j=json.load(open(d/'mixed.json'));expect=json.load(open(d/'packet/interpreted.json'))
h=lambda b:hashlib.sha256(b).hexdigest()
summary={}
for src,source in j['sources'].items():
    cur=j['cases'][src+'/candidate/path-first'];old=j['cases'][src+'/previous/path-first'];up=j['cases'][src+'/upstream/path-first']
    if src in expect:
        assert source['sha256']==expect[src]['source']
        if cur['status']==0:assert cur['sha256']==expect[src]['expected']
    for ed in ['candidate','previous','upstream']:
        x=j['cases'][src+'/'+ed+'/path-first'];y=j['cases'][src+'/'+ed+'/provider-first']
        assert (x['status'],x['sha256'],x['stderr'])==(y['status'],y['sha256'],y['stderr'])
    if src=='hold4':
        assert cur['untouched'] and old['untouched'] and cur['status']==old['status']==1 and cur['stderr']==old['stderr']
        with tempfile.TemporaryDirectory() as tmp:
            f=Path(tmp)/'dest';f.write_bytes(b'sentinel');f.chmod(0o640);os.utime(f,ns=(1000000000,1000000000))
            r=sp.run([d/'native','--set-rpath','$ORIGIN/a','--replace-needed','libchoice.so','VER_2','--output',f,d/'inputs/hold4'],capture_output=True)
            assert r.returncode==1 and r.stderr.decode()==cur['stderr'] and f.stat().st_mtime_ns==1000000000 and f.stat().st_mode&0o777==0o640 and h(f.read_bytes())==expect[src]['expected']
        continue
    assert cur['status']==0 and cur['reads']['symbolTableNames']==source['reads']['symbolTableNames']
    for role in ['linked','mapped']:
        assert [(t,text)for t,idx,text in cur['reads'][role]]==[(1,'VER_2'),(29,'$ORIGIN/a')]
    assert cur['reads']['mappedVersionNeeds'][0][0]=='VER_2'
    assert source['reads']['mappedVersionNeeds'][0][1]==cur['reads']['mappedVersionNeeds'][0][1]
    if src=='one':assert old['sha256']==cur['sha256']
    else:assert old['status']==0 and old['sha256']==cur['sha256']
    if src!='dynbusy':
        for ending in ['-lazy','-eager']:
            assert cur['guest']['new-only'+ending][0]==88 and cur['guest']['old-only'+ending][0]==127
            assert up['guest']['new-only'+ending][0]==127 and up['guest']['old-only'+ending][0]==35
for k,v in j['companions'].items():
    if v['previous']['status']==0:assert v['candidate']['status']==0 and v['candidate']['sha256']==v['previous']['sha256']
    if k.endswith('/forced'):assert v['candidate']==v['previous']
r=json.load(open(d/'relocated.json'))
assert len(r)==36 and all(v['status']==(35 if '/original/' in k else 127 if '/withdrawn/' in k else 88) for k,v in r.items())
suite=json.load(gzip.open(d/'suite.json.gz'));assert all(suite['same'].values()),suite['same']
print('PASS exact outputs, refusal and mode/mtime, path/NEEDED projection, retained symbols and version auxiliaries, moved packages and compatible prior controls')
print('Official',dict(collections.Counter(suite['official'].values())),'local',dict(collections.Counter(suite['local'].values())),suite['property'])
