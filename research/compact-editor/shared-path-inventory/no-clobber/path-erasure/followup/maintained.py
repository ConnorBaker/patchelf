from pathlib import Path
import hashlib,json,gzip,subprocess,sys,os
d=Path(sys.argv[1]).resolve();sys.path.insert(0,str(d/'editor/tests'))
import comparison as c, resolution_note as n
h=lambda b:hashlib.sha256(b).hexdigest()
history=Path('/nix/store/06vv1xkkvplq5jsbdl7kwacs2ll47myl-patchelf-0.15.2/bin/patchelf')
out={}
for name in ['selected','delete','checked','stage','compact']:
    from tempfile import TemporaryDirectory
    temp=TemporaryDirectory(prefix='held-');w=Path(temp.name)
    cases=[]
    def run(argv,**kwargs):
        if str(argv[-1]).endswith('/legacy-cache') and '--replace-needed' in argv:
            src=Path(argv[-1]);folder=src.parent
            tool=argv[0];subject=folder/('subject-0' if tool==d/'cpp' else 'subject-1')
            tmp=folder/'old-writer'
            c.run([history,'--remove-rpath','--output',tmp,subject])
            assert tmp.read_bytes()==src.read_bytes()
            target=folder/'restored';target.write_bytes(b'unchanged');target.chmod(0o755)
            p=c.run(argv,ok=False)
            action=argv[argv.index('--print-rpath')+1]
            cases.append({'tool':tool.name,'op':action,'source':h(src.read_bytes()),'output':h(target.read_bytes()),
                          'status':p.returncode,'stdout':p.stdout,'stderr':p.stderr,'sentinel':target.read_bytes()==b'unchanged'})
            if p.returncode:
                assert tool==d/name and name in ('selected','delete') and p.stdout=='\n' and target.read_bytes()==b'unchanged'
                raise StopIteration
            return p
        return c.run(argv,**kwargs)
    try:
        n.check(d/'cpp',d/name,w,run,c.sections)
        assert name in ('checked','stage','compact')
    except StopIteration: pass
    out[name]=cases
    temp.cleanup()
assert all(len(v)==(3 if k in ('delete','selected') else 4) for k,v in out.items())
Path(sys.argv[2]).write_bytes(gzip.compress((json.dumps({'source':str(history),'old_writer_sha256':h(history.read_bytes()),'editors':{k:h((d/k).read_bytes()) for k in ['cpp',*out]},'focused_maintained':out},sort_keys=True,indent=2)+'\n').encode(),mtime=0))
