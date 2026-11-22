"""Run the class-aware source qualifier and the separate encode-body observer on original fixtures."""
import hashlib
from pathlib import Path
import runpy
from sources import CLASS

def exercise(t,call,sdk,installed=None):
    fixture=runpy.run_path(str(CLASS/'fixture.py'));old=runpy.run_path(str(CLASS/'replay.py'))['base']
    rows={'529':(fixture['sampled'](fixture['original']()),'Z','857050411ef99f5a234ae542ab0c4bcb9058cab27f525dae31f61f1bef0807ed')}
    if installed:
        source=installed.read_bytes()
        assert hashlib.sha256(source).hexdigest()=='e7808cb1d5adf241cb251ac0cb0f3b4497f404880aca38338126d740e64d567f'
        geom=runpy.run_path(str(old['parent']['publication']/'replay.py'))
        for offset,digest in [('40','a2623160b4866425a23de82486a00da0737ce2f1ffd9d507c322c42b2ee0fbf8'),
                              ('43','a4c11e9a1e32a5ab43e03de3d30650a44b8785890fc7c9a51ffba73b5bc4eebf')]:
            rows[offset]=(geom['with_os'](geom['zero_comment'](source),int(offset),1),'$ORIGIN/../lib',digest)
    work=t/'cases';work.mkdir()
    for key,(data,request,digest) in rows.items():
        source=work/key;source.write_bytes(data);out=work/(key+'.out')
        line=call('proof',sdk/'lean','--run','ClassWitness.lean',source,request,out).strip()
        assert hashlib.sha256(out.read_bytes()).hexdigest()==digest
        print(key,line)
        if key=='529':
            observed=work/'original-case'
            print(call('struct',sdk/'lean','--run','OriginalCase.lean',source,request,observed).strip())
            assert hashlib.sha256(observed.read_bytes()).hexdigest()==digest
        else:
            encoding=work/(key+'.encoded')
            print(call('stored',sdk/'lean','--run','ValidityCases.lean',source,encoding,'ok','ok' if key=='43' else 'OS program payload changed').strip())
            assert hashlib.sha256(encoding.read_bytes()).hexdigest()==('536029cb9d242950b125f2a910e655b0bdcb1db39d227651e947611756f5fcc8' if key=='40' else digest)
