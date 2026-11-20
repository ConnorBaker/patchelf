"""Pin classifications separately from constructing and invoking the requests."""
import hashlib,json,sys,platform,os,subprocess
from pathlib import Path
from check import store,sha

def main(work):
    tst=work/'test1'
    report=json.loads((tst/'result.json').read_text())
    sources=json.loads((work/'sources/sources.json').read_text())
    hashbytes=store.split('-')[0].encode();changed=bytes(1)+b'X'*31
    primary={'pool':'80f54a2fa48d3e82b4ef93416231721cdf0b329dc0227715792acd14ba8521fb',
             'independent':'5602e2a5adcd21ba8b9ae4acbd647b5c981232ba7401aa3e8282a03f9024a322'}
    result=[]
    for r in report['controls']:
        kind,case=r['kind'],r['case'];src=sources[kind];assert r['src']==primary[kind]
        bad={'unmapped':'no single runtime file origin','index-and-path-hash':'requested mapped application bytes changed'}
        out=dict(kind=kind,case=case,watch=r['watches'],original=src['img_sha256'],rc=r['rc'])
        if case in bad:
            assert r['rc']!=0 and r['destination_unchanged'] and bad[case] in r['stderr']
            out.update(why=bad[case],previous_destination_preserved=True)
        else:
            assert r['rc']==0
            e=r['edited'];s=r['original'];n=e['native']['now']
            expected=hashbytes if kind=='independent' else {'none':changed,'accessor':hashbytes,
                'code-and-data':hashbytes,'first':hashbytes[:1]+b'X'*31,'last31':b'X'+hashbytes[1:],'index':changed}[case]
            assert bytes.fromhex(n['index0_to31_hex'])==expected
            assert bool(e['found'])==(expected==hashbytes)
            assert e['native']['lazy']==n and s['native']['lazy']==s['native']['now']
            assert s['native']['now']['paths']==[[29,'/nix/store/'+store+'/path']]
            assert e['native']['now']['paths']==[[29,'$ORIGIN/new']]
            origins=[(src['watch_va'],32),(src['path_va']+len('/nix/store/'),32)]
            extra=json.loads(subprocess.check_output([sys.executable,Path(__file__).with_name('native.py'),'now',tst/(kind+'-'+case+'.so'),
                *[f'{x},{y}' for x,y in origins]]))['extra']
            assert extra[0]==n['index0_to31_hex']
            out.update(output=e['sha256'],watch_va=n['watch_va'],accessor_32=extra[0],original_path_hash_address_32=extra[1],
                       nix=bool(e['found']),print=e['printed_hex'])
        result.append(out)
    assert len(result)==17 and sum(r['rc']==0 for r in result)==13
    compact=dict(gnu_ld=subprocess.check_output(['ld','--version'],text=True).splitlines()[0],
        libc=os.confstr('CS_GNU_LIBC_VERSION'),machine=platform.machine(),host_page=os.sysconf('SC_PAGESIZE'),
        qualifiers='real native dlopen/dlinfo/dlsym read_hash(0..31); RTLD_LAZY and RTLD_NOW; real Nix scanForReferences',
        origin='3bc1e03b code-read; GNU-linked ADR/LDRB plus dynamic RUNPATH index independently derived',
        src=sources,scanner=report['scanner'],printer=report['printer'],result=result)
    (work/'verified.json').write_text(json.dumps(compact,indent=2)+'\n')
if __name__=='__main__':main(Path(sys.argv[1]))
