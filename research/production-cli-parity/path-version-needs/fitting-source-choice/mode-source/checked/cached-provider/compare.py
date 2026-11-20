"""Compare two providers with identical contents and distinct filesystem identities."""
import argparse, gzip, hashlib, json, os, re, shutil, struct, subprocess, tempfile
from pathlib import Path

def sha(b):
    return hashlib.sha256(b).hexdigest()

def wire(file, provider):
    b = file.read_bytes()
    assert b[:6] == b'\x7fELF\x02\x01'
    header = struct.unpack_from('<16sHHIQQQIHHHHHH', b)
    _, _, _, _, _, ph, sh, _, _, pn, pc, sn, sc, ni = header
    secs = [struct.unpack_from('<IIQQQQIIQQ', b, sh+i*sn) for i in range(sc)]
    names = b[secs[ni][4]:][:secs[ni][5]]
    named = [s[4:6] for s in secs if names[s[0]:].split(b'\0', 1)[0] == b'.note.nixos.ldcache']
    note = []
    interp = None
    for i in range(pc):
        kind, _, off, _, _, size, _, _ = struct.unpack_from('<IIQQQQQQ', b, ph+i*pn)
        if kind == 3:
            interp = b[off:off+size-1].decode()
        if kind != 4:
            continue
        p = off
        while p+12 <= off+size:
            count, length, typ = struct.unpack_from('<III', b, p)
            data = p+12+((count+3)//4)*4
            end = data+((length+3)//4)*4
            if end > off+size:
                break
            owner = b[p+12:p+12+count].rstrip(b'\0')
            if owner == b'NixOS' or [p,end-p] in [list(x) for x in named]:
                note.append(dict(program=i, pos=p, size=end-p, owner=owner.decode(), type=typ,
                    digest=sha(b[p:end]), provider=b'='+os.fsencode(provider) in b[data:data+length]))
            p = end
    key = provider.parts[3][:32].encode()
    offsets = [m.start() for m in re.finditer(key, b)]
    return dict(digest=sha(b), named=named, notes=note, keyOffsets=offsets, interp=interp)

def guest(file, role, provider, cli, ld, listing=False):
    d = file.parent
    env = dict(PATH=os.defpath, LANG='C', HOME=str(d), XDG_CACHE_HOME=str(d/'cache'),
               XDG_STATE_HOME=str(d/'state'), NIX_USER_CONF_FILES='/dev/null',
               NIX_CONF_DIR=str(d/'no-conf'), LD_DEBUG='libs')
    if role == 'lib':
        env['LD_PRELOAD'] = str(file)
    command = [str(file if role=='cli' else cli), '--extra-experimental-features','nix-command',
               '--offline','--store','dummy://','store','info','--json']
    p = subprocess.run(([str(ld), '--list', command[0]] if listing else (([str(ld)] if ld else []) + command)), env=env, capture_output=True, text=True, timeout=90)
    inits = [Path(s.strip()) for s in re.findall(r'calling init: ([^\n]+)', p.stderr)]
    hits = [s for s in inits if s.name == provider.name]
    if listing:
        hits = [Path(x) for x in re.findall(r'^\s*'+re.escape(provider.name)+r' => (.+?) \(0x', p.stdout, re.M)]
    def identity(path):
        st = path.stat()
        return [st.st_dev, st.st_ino]
    selected = None
    if hits:
        assert len(hits) == 1 and sha(hits[0].read_bytes()) == sha(provider.read_bytes())
        selected = 'private' if hits[0].samefile(d/'providers'/provider.name) else 'original' if hits[0].samefile(provider) else 'other'
    return dict(status=p.returncode, url=json.loads(p.stdout)['url'] if p.returncode==0 and not listing else None,
                selected=selected, selectedIdentity=identity(hits[0]) if hits else None,
                selectedPath=str(hits[0]).replace(str(d),'$PACKAGE') if hits else None,
                errors=[s.strip() for s in p.stderr.splitlines() if 'version ' in s and 'not found' in s][:1])

def main():
    ap=argparse.ArgumentParser()
    for opt in ['repo','cached','ordinary','proposals','loader']:
        ap.add_argument('--'+opt,type=Path,required=True)
    args=ap.parse_args()
    inputs=json.loads(gzip.decompress((args.repo/'research/production-cli-parity/installed-nix-version-needs/requests.json.gz').read_bytes()))['sources']
    report={'alternateLoader':dict(sha256=sha(args.loader.read_bytes())), 'cases':{}}
    with tempfile.TemporaryDirectory() as tmp:
        for role in ('cli','lib'):
            cli=Path(inputs['cli']['path'])
            provider=Path(inputs[role]['provider'])
            d=Path(tmp)/role
            (d/'providers').mkdir(parents=True)
            private=d/'providers'/provider.name
            shutil.copyfile(provider,private)
            assert not private.samefile(provider)
            file=d/Path(inputs[role]['path']).name
            stages={}
            for stage, source in [('source',args.cached/(role+'-cached')),('stationary',args.proposals/('proposed-'+role)),('ordinary',args.ordinary/role/file.name)]:
                shutil.copyfile(source,file)
                file.chmod(0o755)
                stages[stage]=dict(wire=wire(file,provider), guest=guest(file,role,provider,cli,None),
                                   alternate=guest(file,role,provider,cli,args.loader),
                                   alternateList=guest(file,role,provider,cli,args.loader,True))
            for step,item in stages.items():
                expected='original' if step=='source' else 'private'
                assert item['guest']['status']==0 and item['guest']['url']=='dummy://' and item['guest']['selected']==expected
                assert item['alternateList']['status']==0 and item['alternateList']['selected']==expected
            original=stages['source']['wire']; proposal=stages['stationary']['wire']; ordinary=stages['ordinary']['wire']
            assert original['notes']==proposal['notes'] and len(original['notes'])==1 and original['notes'][0]['provider']
            assert len(original['keyOffsets'])==2 and proposal['keyOffsets']==original['keyOffsets'][1:]
            assert original['named']==proposal['named'] and len(original['named'])==1
            assert not ordinary['notes'] and not ordinary['named'] and not ordinary['keyOffsets']
            report['cases'][role]=stages
    print(json.dumps(report,indent=2))
if __name__=='__main__':
    main()
