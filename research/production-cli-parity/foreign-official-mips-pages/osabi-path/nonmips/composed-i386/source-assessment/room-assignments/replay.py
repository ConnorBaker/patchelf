"""Recompile the room/field prefix against a source-bound original product library."""
import argparse, hashlib, json, os, shutil, subprocess, tempfile
from pathlib import Path

packet = Path(__file__).resolve().parent
names = 'Room ScalarRead RoomEffect RoomSelection AtEmit RoomScalar RoomWords MoveWords AllocationPrefix'.split()
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def bindings(work, lib, sdk, env):
    rows = {}
    def visit(name):
        if name in rows:
            return
        base = (work if name in names else lib) / name.replace('.', '/')
        source = Path(str(base) + '.lean')
        parents = {}
        paths = subprocess.check_output([sdk/'lean', '--deps', source], env=env, cwd=work, text=True)
        for path in map(Path, paths.splitlines()):
            for root in (work, lib):
                if path.is_relative_to(root):
                    parent = '.'.join(path.relative_to(root).with_suffix('').parts)
                    parents[parent] = digest(path)
                    visit(parent)
                    break
        text = source.read_text().splitlines()
        rows[name] = dict(source=digest(source), physical=len(text), nonblank=sum(bool(x.strip()) for x in text),
                          parents=parents, facets={p.name.removeprefix(base.name):digest(p)
                          for p in base.parent.glob(base.name+'.*') if p.suffix != '.lean' and
                          ('.olean' in p.suffixes or p.suffix=='.ir')})
    visit('AllocationPrefix')
    return dict(lean=digest(sdk/'lean'), modules=rows)

def main():
    parser=argparse.ArgumentParser()
    for k in ('repo','lib','sdk'):
        parser.add_argument('--'+k,type=Path,required=True)
    a=parser.parse_args()
    repo,lib,sdk=(p.resolve() for p in (a.repo,a.lib,a.sdk))
    def blob(pin,path):
        return subprocess.check_output(['git','-C',repo,'show',pin+':'+path])
    pin='4c4ae8dee253e9ccf5c35f8582fdbe8826829605'
    root='research/production-cli-parity/'
    foreign=root+'foreign-official-mips-pages/'
    reuse={'Room':root+'path-insertion/Room.lean',
          'ScalarRead':foreign+'osabi-path/nonmips/composed-i386/source-assessment/append-row/ScalarRead.lean',
          'RoomEffect':foreign+'residual-consumers/backing-insertion/source-geometry/RoomEffect.lean'}
    with tempfile.TemporaryDirectory(prefix='i386-room-prefix-') as tmp:
        w=Path(tmp)
        env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[w,lib])),PATH=str(sdk)+os.pathsep+os.environ['PATH'])
        for name in names:
            source=w/(name+'.lean')
            if name in reuse:
                source.write_bytes(blob(pin,reuse[name]))
            else:
                shutil.copyfile(packet/source.name,source)
            if name=='RoomEffect':
                subprocess.run(['patch','--silent',source,packet/'RoomEffect.patch'],cwd=w,check=True)
            subprocess.run([sdk/'lean','-DwarningAsError=true','-o',name+'.olean',source.name],cwd=w,env=env,check=True)
        assert bindings(w,lib,sdk,env)==json.loads((packet/'bindings.json').read_text())
        subprocess.run([sdk/'leanchecker','AllocationPrefix'],cwd=w,env=env,check=True)
        (w/'source').write_bytes(blob('2b4b49d3','tests/no-rpath-prebuild/no-rpath-i386'))
        assert digest(w/'source')=='abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70'
        shutil.copyfile(packet/'Cases.lean',w/'Cases.lean')
        result=subprocess.check_output([sdk/'lean','-DwarningAsError=true','--run','Cases.lean','source'],cwd=w,env=env,text=True)
        assert result==(packet/'cases.log').read_text()
        print(result,end='')
if __name__=='__main__':
    main()
