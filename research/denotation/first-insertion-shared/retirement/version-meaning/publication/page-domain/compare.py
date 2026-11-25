"""Run the tagged and candidate in-place commands against enrolled programs and source mappings."""
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
ROLES=HERE.parents[1]/"replacement/roles"
sys.path.insert(0,str(ROLES))
P=runpy.run_path(str(ROLES/"pages.py"))
sha=P['sha']

def compare(build, tagged, source, dest):
    new=build/'editor/.lake/build/bin/patchelf'
    assert sha(tagged)==json.loads((ROLES/'factored.json').read_text())['editor_sha256']
    env=dict(PATH=os.defpath,LC_ALL='C')
    sources={'official':source/'vexe-lld','private':source/'zlib-first','edge2098':source/'vexe-lld','edge2099':source/'vexe-lld'}
    work=dest/'package';shutil.copytree(source/'installed',work);(work/'bin').mkdir()
    for distance in (12288,16384):
        alt=dest/f'copy-{distance}';alt.write_bytes(P['move_last_page'](sources['official'].read_bytes(),distance));alt.chmod(0o755);sources[alt.name]=alt
    cases={}; corpus=dest/'cases';corpus.mkdir()
    for kind,src in sources.items():
        model=P['checked_image'](src);expect='42 1.3.2 relocated package\n' if kind=='private' else '42'
        name='$ORIGIN/../lib' if kind=='private' else P['version']['h']['REQUEST']
        if kind.startswith('edge'): name='/'+ 'r'*(int(kind[4:])-1)
        for force in (False,True):
            baseline=None
            for spelling in [None,'4096','8192','16384','32768','65536','131072','3','+4096tail']:
                q=int(spelling or 65536) if spelling!='+4096tail' else 4096
                flags=(['--force-rpath'] if force else [])+(['--page-size',spelling] if spelling else [])
                label=f'{kind}-{int(force)}-{spelling or "default"}';pred=corpus/label;pred.mkdir();shutil.copy2(src,pred/'input');(pred/'path').write_text(name)
                if force:(pred/'force').touch()
                if spelling:(pred/'page').write_text(spelling)
                results={}
                for which,editor in [('tag',tagged),('candidate',new)]:
                    out=work/'bin/app';shutil.copy2(src,out)
                    cmd=subprocess.run([editor,*flags,'--set-rpath',name,'--print-rpath',out],env=env,capture_output=True)
                    expected=q==65536 if which=='tag' else q in P['PAGES']
                    expected=expected and kind!='edge2099'
                    if not expected:
                        assert cmd.returncode==1 and sha(out)==sha(src) and cmd.stdout==b'\n' and cmd.stderr==b'patchelf: no suitable startup DYNAMIC mapping\n',(label,which,cmd)
                        results[which]=dict(refused=True);continue
                    assert cmd.returncode==0 and cmd.stdout==b'\n' and cmd.stderr==b'',(label,which,cmd)
                    h=sha(out); active=P['checked_image'](out)
                    oldloads,loads=model['loads'],active['loads'];a,b=[(a,b) for a,b in zip(oldloads,loads) if a!=b][0]
                    assert len(oldloads)==len(loads) and sum(a!=b for a,b in zip(oldloads,loads))==1
                    shift=(b[0]-a[0])-(b[1]-a[1]);assert shift==65536 and shift%q==0
                    assert model['pages'].keys()==active['pages'].keys()
                    for x,read in active['pages'].items():
                        assert read['stored_path']==name and all(read[k]==model['pages'][x][k] for k in ('after_relro','dynamic_load_flags','relro'))
                    run=subprocess.run([out],env=env,check=True,capture_output=True,text=True);assert run.stdout==expect
                    role=subprocess.run(['readelf','-dW',out],env=env,capture_output=True,text=True,check=True).stdout
                    assert ('(RPATH)' in role)==force and ('(RUNPATH)' in role)!=force
                    if baseline is None:baseline=h
                    assert h==baseline
                    results[which]=dict(sha256=h,process=run.stdout,displacement=shift)
                cases[label]=dict(source=sha(src),original_worlds=list(model['pages']),quantum=spelling,**results)
    sdk=os.environ.get('LEAN_SDK_BIN',str(Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.36.0-rc2-linux_aarch64/bin'))
    e=build/'editor';env=os.environ|dict(CASES=str(corpus),PATH=sdk+':'+os.environ['PATH']);subprocess.run(['lake','-d','proofs','env','lean',HERE/'Predict.lean'],cwd=e,env=env,check=True)
    for name,row in cases.items():
        offer=corpus/name/'offer'; row['offer']=sha(offer) if offer.exists() else None
        row['inner'],row['prior'],row['version_read']=[v=='true' for v in (corpus/name/'readers').read_text().split()]
        row['refusal']=(corpus/name/'refusal').exists()
        if row['offer']: assert row['offer']==row['candidate'].get('sha256'),(name,row)
        if row['refusal']: assert row['candidate']['refused'],(name,row)
        if name.startswith(('official-','edge')):
            assert row['offer']==row['candidate'].get('sha256') and row['refusal']==row['candidate'].get('refused',False),(name,row)
    return dict(source_tag='22c7383239b521b2f0cdf249ddb52704761bcda5',tagged=sha(tagged),candidate=sha(new),cases=cases)

if __name__=='__main__':
    with TemporaryDirectory(prefix='patchelf-quantum-cases-') as w:
        print(json.dumps(compare(*(Path(s).resolve() for s in sys.argv[1:]),Path(w)),indent=2))
