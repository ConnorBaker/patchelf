#!/usr/bin/env python3
"""Recheck the full old/new flagFile on the 779 Lake-built product; use no native build."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
VERSION = '779d9fe0b'
PATCH = '94ede7c642d4a5b49baf95ab71d8f08ea15b8ea280aaa22a2bb33fdbf8d230c3'
FLAGS = 'c005642fdb9bc3d197a99a32e30c47a03f481d1e8976ec460f3d34c41dcb6690'
LEDGER = '4472a2985fc6436ccad347ba59ff5767afe02ed9280dff20ca54ccac7dc0840b'
NAMESPACE = 'Patchelf.CLI.FallbackComparison'
END = '\nend ' + NAMESPACE + '\n'
ARGS = '(a : FlagArgs) (opts : Options) (path : System.FilePath) (input : ByteArray) (foreign : Bool)'

def digest(data):
    return hashlib.sha256(data).hexdigest()

def git(repo, ref, name):
    return subprocess.check_output(['git', '-C', repo, 'show', ref + ':' + name])

def header(*imports):
    return 'module\n' + ''.join('public import ' + m + '\n' for m in imports) + (
        '@[expose] public section\nnamespace ' + NAMESPACE + '\nopen Patchelf.Elf\n\n')

def sections(old, new):
    # Extract by unique landmarks from Git and the exact deployable patch. Old/new whole
    # declarations are checked definitionally against the same continuation context.
    def arm(b):
        return b[b.index('def flagFile ('):b.index('\ndef flagHelp')]
    old_file, new_file = arm(old), arm(new)
    old_tail = old_file[old_file.index('  let ordinary ← (ordinaryPathOutput a opts input).toBaseIO'):]
    new_tail = new_file[new_file.index('  let pe ← ordinaryPathInput a input\n  let ordinary ←'):]
    begin = old_tail.index('          let moved := do')
    stop = old_tail.index('          if let .ok out := moved then')
    body = old_tail[old_tail.index('            let parsed ←',begin):stop]
    cold = 'def coldMove (input raw : ByteArray) : Except String ByteArray := do\n' + ''.join(
        x[10:] for x in body.splitlines(keepends=True))
    hot = new[new.index('def moveOrdinaryPool ('):new.index('def flagFile (')]
    args = ' a opts path input foreign'
    ifs = old_tail[old_tail.index('    if !foreign'):begin] + old_tail[stop:].replace(':= moved then', ':= move raw then')
    recovery = ('def recover ' + ARGS + '\n    (move : ByteArray → Except String ByteArray) '
        '(why : IO.Error) : IO Unit := do\n' + ''.join(x[2:] for x in ifs.splitlines(keepends=True)))
    def wrapped(label, text, call):
        return ('def ' + label + ' ' + ARGS + ' : IO Unit := do\n' + text[:text.index('    if !foreign')] +
                '    recover' + args + ' (' + call + ') why\n')
    comp = header('Patchelf.CLI.Flags') + '\n'.join([cold, recovery, wrapped('oldTail',old_tail,'coldMove input'),
        hot.rstrip()+'\n',wrapped('newTail',new_tail,'moveOrdinaryPool input pe.elf')]) + END
    context = old_file[:-len(old_tail)].replace('def flagFile (','def context '
        '(tail : FlagArgs → Options → System.FilePath → ByteArray → Bool → IO Unit)\n    (') + '  tail'+args+'\n'
    projected = new_file.replace('def flagFile (','def proposed (',1)
    bridge = ('def literal '+ARGS+' : IO Unit := do\n'+old_tail+
        '\ntheorem selected : literal = oldTail := rfl\n'
        'theorem entry : flagFile = context literal := by\n  unfold flagFile context\n  rfl\n'
        'theorem proposedEntry : proposed = context newTail := by\n  unfold proposed context\n  rfl\n')
    return {'Compare':comp, 'Context':header('Compare')+context+END,
            'Proposed':header('Compare')+projected+END, 'Bridge':header('Context','Proposed')+bridge+END}

def validate_bindings(args, ledger):
    verified = set()
    modules = ledger['modules']
    for name, row in modules.items():
        ref, src, repo, lib = VERSION, 'lean/'+row['source'], args.repo, args.lib
        if name.startswith('Cli.'):
            ref, src, repo, lib = ledger['Cli'], row['source'].removeprefix('.lake/packages/Cli/'), args.cli, args.cli_lib
        assert digest(git(repo,ref,src)) == row['sourceSHA'], name
        for suffix, expected in row['facets'].items():
            assert digest((lib/(name.replace('.','/')+suffix)).read_bytes()) == expected, (name,suffix)
        verified.add(name)
    for name, row in modules.items():
        assert verified.issuperset(row['direct'])
        for dep, hashes in row['compilerBindings'].items():
            assert dep in verified
            if isinstance(hashes, dict):
                for facet, value in hashes.items():
                    assert modules[dep]['facets'][facet.split(dep.replace('.', '/'))[-1]] == value, (name,dep,facet)
    return len(verified)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ['repo','lib','cli','cli-lib','sdk','ledger','report']:
        parser.add_argument('--'+arg, type=Path, required=True)
    a=parser.parse_args()
    for key,value in vars(a).items():
        setattr(a,key,value.resolve())
    assert digest(a.ledger.read_bytes()) == LEDGER
    ledger=json.loads(gzip.decompress(a.ledger.read_bytes()))
    count=validate_bindings(a,ledger)
    old=git(a.repo,VERSION,'lean/Patchelf/CLI/Flags.lean').decode()
    patch=(HERE/'ordinary-pool.patch').read_bytes()
    assert digest(patch)==PATCH
    with tempfile.TemporaryDirectory(prefix='lean-fallback-law-') as name:
        root=Path(name)
        flags=root/'lean/Patchelf/CLI/Flags.lean'
        flags.parent.mkdir(parents=True)
        flags.write_text(old)
        subprocess.run(['git','apply','--whitespace=error','-'],cwd=root,input=patch,check=True)
        new=flags.read_text()
        assert digest(new.encode())==FLAGS
        sources=sections(old,new)
        for m in ['Errors','Laws','Arm','Whole']:
            sources[m]=(HERE/(m+'.lean')).read_text()
        order=['Compare','Context','Proposed','Bridge','Errors','Laws','Arm','Whole']
        env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[root,a.lib,a.cli_lib])),
                 PATH=str(a.sdk)+os.pathsep+os.environ['PATH'])
        receipt={}
        for m in order:
            source=sources[m]
            (root/(m+'.lean')).write_text(source)
            r=subprocess.run([a.sdk/'lean','-DwarningAsError=true','-o',m+'.olean',m+'.lean'],
                             cwd=root,env=env,check=True,text=True,capture_output=True)
            receipt[m]={'physical':len(source.splitlines()),'sourceSHA':digest(source.encode()),
                        'olean':digest((root/(m+'.olean')).read_bytes())}
        declarations=[NAMESPACE+'.'+name for src in sources.values() for name in re.findall(
            r'^(?:theorem|def) (\w+)',src,re.MULTILINE)]
        (root/'Axioms.lean').write_text('import Whole\n'+'\n'.join('#print axioms '+n for n in declarations)+'\n')
        ax=subprocess.check_output([a.sdk/'lean','-DwarningAsError=true','Axioms.lean'],cwd=root,env=env,text=True)
        for line in ax.splitlines():
            assert ('does not depend on any axioms' in line or
                    set(re.search(r'\[(.*)\]',line).group(1).split(', ')) <= {'propext','Classical.choice','Quot.sound'}),line
        assert len(ax.splitlines())==len(declarations)
        subprocess.run([a.sdk/'leanchecker','-v','--fresh','Whole'],cwd=root,env=env,check=True)
        a.report.write_text(json.dumps({'candidate':VERSION,'flagsSHA':FLAGS,'Main_base':ledger['cost'],
            'FlagsLines':[len(old.splitlines()),len(new.splitlines())],'boundModules':count,
            'kernel':'leanchecker --fresh Whole: success','axioms':ax.splitlines(),'modules':receipt},indent=2)+'\n')

if __name__=='__main__':
    main()
