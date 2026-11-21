"""Check the independent full-file prediction (input rows plus four licensed cache cells)."""
import hashlib,json,struct
from pathlib import Path
sha=lambda b:hashlib.sha256(b).hexdigest()
def prediction(a, data):
    assert sha(a)=='f48fc746a718e132fadbd5f7ae61e1a52f065a9c4957d7bec825cf44aef7a6c8'
    assert struct.unpack_from('<IIII',a,5032)==(29,136,1,126)
    pool=a[888:1032]
    ref=pool.index(data+b'\0')
    b=bytearray(a)
    b[5040:5048]=a[5032:5040]
    struct.pack_into('<II',b,5032,1,ref)
    for pos,n in [(468,4),(11004,4),(11008,4),(12288,80)]: b[pos:pos+n]=bytes(n)
    return bytes(b)
def main():
    a=Path('cached').read_bytes()
    for n,p in [('readd',b'libbar.so'),('reverse',b'libbar.so'),('changed',b'libfoo.so'),('arg-found',b'libbar.so\0$ORIGIN')]:
        assert (Path('latest')/n).read_bytes()==prediction(a,p)
    assert (Path('latest')/'absent').read_bytes()==a==(Path('old')/'absent').read_bytes()
    rows={}
    for prefix in ['old','new','latest','cpp']:
        rows[prefix]={p.name:{'size':p.stat().st_size,'sha256':sha(p.read_bytes())} for p in sorted(Path(prefix).iterdir()) if p.is_file()}
    assert rows['latest']==rows['new']
    assert [k for k in rows['old'] if rows['old'][k]!=rows['latest'][k]]==['changed','readd','reverse']
    Path('bytes.json').write_text(json.dumps(rows,indent=2)+'\n')
if __name__=='__main__':main()
