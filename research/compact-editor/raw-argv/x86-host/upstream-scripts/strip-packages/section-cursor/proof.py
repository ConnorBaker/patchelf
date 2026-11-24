"""Check the release's actual pool choice and the existing Nix zlib NOTE certificate."""
from pathlib import Path
import argparse
import hashlib
import os
import shutil
import subprocess as sp
import tempfile

here = Path(__file__).resolve().parent
root = Path(sp.check_output(['git', '-C', here, 'rev-parse', '--show-toplevel'], text=True).strip())
affine = root / 'research/compact-editor/resolution-note/first-build/affine-resource'
old = sp.check_output(['git', '-C', root, 'show', 'fd0e939c8:editor/Editor/Dynamic.lean'], text=True)
source = '/nix/store/nw9zbfc171gdsali7fcgl6rayfy5ykkx-zlib-1.3.2/lib/libz.so.1'


def definition(text, signature, end):
    return signature + text.split(signature, 1)[1].split(end, 1)[0].rstrip() + '\n'


def place(text):
    body = definition(text, 'private def place ', '/-- Only the ELF readers')
    for field in ['placementReads', 'metadata', 'strtab', 'load', 'pool', 'ps', 'ss']:
        body = body.replace('v.' + field, '(Image.' + field + ' v)')
    return body


def produce(cwd, selected):
    pinned = definition(old, 'def freshPlace ', '\nprivate def Image.placementReads')
    (cwd / 'Default.lean').write_text("""import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
namespace Baseline
open Editor Editor.Header Editor.Dynamic
open private require unique mapped from Editor.Dynamic
abbrev E := Except String
""" + pinned.replace('def freshPlace ', 'def pinned ', 1) + """theorem unchanged (src payload ps ss metadata support spans alignment page note) :
    freshPlace src payload ps ss metadata support spans alignment page note =
    pinned src payload ps ss metadata support spans alignment page note := rfl
#print axioms unchanged
end Baseline
""")
    choice = place(selected).replace('private def place ', 'def choose (finish : (Bool → Except String Writes) → Except String Writes) ', 1)
    assert choice.count('attempt true <|> attempt false') == 1
    (cwd / 'Admission.lean').write_text("""import Default
import Batteries.Tactic.OpenPrivate
namespace Admission
open Editor Editor.Header Editor.Dynamic
open private Image Image.pool Image.ps Image.ss Image.strtab Image.load Image.metadata
  Image.placementReads tailPool? poolFields require place from Editor.Dynamic
abbrev E := Except String
""" + choice.replace('attempt true <|> attempt false', 'finish attempt') +
        place(old).replace('private def place ', 'def incumbent ', 1) + (here / 'admission.inc').read_text())
    for name in ['OriginalPlace', 'Backing', 'Source']:
        shutil.copy(affine / f'{name}.lean', cwd)
    sp.run(['patch', '-p0', '-i', affine / 'packed.patch'], cwd=cwd, check=True)
    original = cwd / 'OriginalPlace.lean'
    original.write_text(original.read_text().replace('import Editor.Dynamic', 'import Default', 1).replace(
        '    unfold freshPlace', '    rw [Baseline.unchanged]\n    unfold Baseline.pinned', 1))
    probe = (affine / 'Probe.lean').read_text()
    probe = probe[:probe.index('open private')] + probe[probe.index('#eval'):]
    probe = probe[:probe.index('  let v ← IO.ofExcept (image b)')] + probe[probe.index('  let some mem'):]
    probe = probe.replace('),(false,pool,rs.1,rs.2)', ')')
    (cwd / 'Note.lean').write_text(probe)
    shutil.copy(root / 'research/dynamic-path-window/backing/CongruentPlacement.lean', cwd)
    shutil.copy(here / 'Residue.lean', cwd)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('editor', type=Path, help='built editor directory for either frozen candidate')
    ap.add_argument('batteries', type=Path, help='built Batteries .lake/build/lib/lean')
    ap.add_argument('--zlib', type=Path, default=Path(source))
    a = ap.parse_args()
    editor = a.editor.resolve()
    selected = (editor / 'Editor/Dynamic.lean').read_bytes()
    assert hashlib.sha256(selected).hexdigest() in {
        '2a59cb6e09f82793c2d4db08389e609b3f511b7e04c943ecf750d8519866da54',
        'f0a9b4a7b40d3e016d80bfa2b7691ca7f2929aac61f32875f83d2e7514a811c7'}
    assert hashlib.sha256(a.zlib.read_bytes()).hexdigest() == '1455e102720bad94e13e096bf62c2cfbe988dbeb77c9da89fb7d20c1693667d5'
    with tempfile.TemporaryDirectory(prefix='elf-place-proof.') as tmp:
        cwd = Path(tmp)
        produce(cwd, selected.decode())
        lib = editor / '.lake/build/lib'
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [cwd, lib / 'lean', a.batteries.resolve()])), CACHE_CASE=tmp)
        def checked(argv): sp.run(argv, cwd=cwd, env=env, check=True)
        for mod in ['CongruentPlacement', 'Residue', 'Default', 'Admission', 'OriginalPlace', 'Backing', 'Source']:
            checked(['lean', '-o', f'{mod}.olean', f'{mod}.lean'])
        for mod in ['Admission', 'Source', 'Residue']:
            checked(['leanchecker', '--fresh', mod])
        shutil.copy(a.zlib, cwd / 'source')
        checked([editor / '.lake/build/bin/patchelf', '--build-resolution-cache', '--output', 'cache', 'source'])
        checked(['lean', '--load-dynlib=' + str(lib / 'libelf__editor_Editor.so'), 'Note.lean'])
