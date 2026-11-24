"""Rebind the two proof arrangements to the same released ordinary editor."""
import argparse, hashlib, json, os, shutil, subprocess, sys, tempfile
from pathlib import Path

sys.dont_write_bytecode = True
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from replay import BASE, BAT, INPUTS, REPO, read
from packages import comparisons

def compare(root,args):
    lib=args.library
    if lib is None:
        with tempfile.TemporaryFile() as archive:
            subprocess.run(['git','archive',BASE,'editor'],cwd=REPO,stdout=archive,check=True)
            archive.seek(0)
            subprocess.run(['tar','-x'],cwd=root,stdin=archive,check=True)
        subprocess.run(['lake','build','Editor.DynamicPrefixProof'],cwd=root/'editor',check=True)
        lib=root/'editor/.lake/build/lib/lean'
    surfaces=[]
    for shared in [False,True]:
        d=root/('shared' if shared else 'separate')
        (d/'Editor').mkdir(parents=True)
        env=dict(os.environ,LEAN_PATH=str(d))
        def run(*cmd,**opts): return subprocess.run(cmd,env=env,cwd=d,check=True,**opts)
        for mod,expected in json.loads((HERE.parent/'bindings.json').read_text()).items():
            file=Path('Editor',mod+'.olean')
            assert hashlib.sha256((lib/file).read_bytes()).hexdigest()==expected
            shutil.copyfile(lib/file,d/file)
        (d/'Editor/DynamicPrefixProof.lean').write_bytes(read(REPO,BASE,'editor/Editor/DynamicPrefixProof.lean'))
        original=read(REPO,INPUTS,'research/compact-editor/field-codec/OriginalFlagWire.lean').decode()
        wire=original.split('/-- The source flags')[0]+'end Editor.Dynamic\n'
        (d/'Wire.lean').write_text(wire.replace('if_pos','ite_eq_left').replace('if_neg','ite_eq_right'))
        (d/'Terminal.lean').write_bytes(read(REPO,'134e0228e','research/compact-editor/foreign-path-inventory/terminal-row/Terminal.lean'))
        if shared:
            files=['Editor/DynamicWire','Editor/DynamicPrefixProof','Editor/TerminalRow']
            for mod in files: (d/(mod+'.lean')).write_bytes(read(REPO,'0e9bd9620e7e8ce01b9d6e62d521e5f19f2470fd','editor/'+mod+'.lean'))
            # Only the archived case clients import the former bare module name.
            (d/'Terminal.lean').write_text('import Editor.TerminalRow\n')
        else: files=['Wire','Editor/DynamicPrefixProof','Terminal']
        if not shared or args.cases:
            tool=Path('Batteries/Tactic/OpenPrivate')
            (d/tool).parent.mkdir(parents=True)
            (d/tool.with_suffix('.lean')).write_bytes(read(args.batteries,BAT,str(tool)+'.lean'))
            run('lean','-DwarningAsError=true','-o',str(tool)+'.olean',str(tool)+'.lean')
        for mod in files: run('lean','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',mod+'.olean',mod+'.lean')
        if shared and args.cases: run('lean','-o','Terminal.olean','Terminal.lean')
        sizes=[(d/(m+'.lean')).read_bytes() for m in files]
        print(d.name,sum(x.count(b'\n') for x in sizes),sum(map(len,sizes)),flush=True)
        laws=['Editor.Dynamic.addDebug_spare','Editor.Dynamic.noDefaultLib_existing','Editor.Dynamic.flags1_cell',
              'TerminalRow.atStop','TerminalRow.insert']
        (d/'Audit.lean').write_text('import '+('Editor.TerminalRow' if shared else 'Terminal')+'\n'+''.join('#check '+x+'\n#print axioms '+x+'\n' for x in laws))
        surface=run('lean','-o','Audit.olean','Audit.lean',stdout=subprocess.PIPE).stdout
        surfaces.append(surface)
        run('leanchecker','--fresh','Audit')
        if args.cases: comparisons(d,env)
    assert surfaces[0]==surfaces[1]

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--library',type=Path,help='optional matching release library')
    p.add_argument('--batteries',type=Path,default=Path.home()/'Packages/mathlib4/.lake/packages/batteries')
    p.add_argument('--cases',action='store_true')
    a=p.parse_args()
    assert 'version 4.36.0-rc2' in subprocess.check_output(['lean','--version'],text=True)
    with tempfile.TemporaryDirectory() as t: compare(Path(t),a)
