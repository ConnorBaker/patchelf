"""Check the four previous command builders against an already built proof package."""
import argparse
from pathlib import Path
import subprocess
import tempfile

parser = argparse.ArgumentParser()
parser.add_argument('previous', type=Path, help='original editor/proofs directory')
parser.add_argument('current', type=Path, help='modified editor/proofs directory with built clients')
args = parser.parse_args()

one = (args.previous / 'OneInput.lean').read_text()
soname = (args.previous / 'SonameFile.lean').read_text()

def copy(text, start, end, old, new):
    lo = text.index(start)
    return text[lo:text.index(end, lo)].rstrip().replace(old, new, 1)

body = [
    'import SonameFile', 'open Editor CommandLaw',
    'open private Word Word.text NameSet Command Command.mk from Main',
    'open private CommandLaw.debugging from OneInput',
    'open private OrderedNames.cmd from SonameFile',
    copy(one, 'def CommandLaw.fileCommand', 'abbrev CommandLaw.start', 'CommandLaw.fileCommand', 'oldConfig'),
    copy(one, 'abbrev CommandLaw.appendInput', 'theorem CommandLaw.plainInput', 'CommandLaw.appendInput', 'oldPush'),
    copy(one, 'private def debugging', 'private def oneAction', 'debugging', 'oldDebug'),
    copy(soname, 'private def cmd', 'private theorem parsed', 'def cmd', 'def oldSoname'),
    'example : @CommandLaw.fileCommand = @oldConfig := rfl',
    'example (w : Word) (c : Command) : CommandLaw.appendInput w c = oldPush w c := by cases c; rfl',
    'example (c : Command) (d : Bool) : CommandLaw.debugging c d = oldDebug c d := by cases c; rfl',
    'example : @OrderedNames.cmd = @oldSoname := rfl',
]
with tempfile.TemporaryDirectory(prefix='patchelf-command-record-') as scratch:
    source = Path(scratch, 'Comparison.lean')
    source.write_text('\n\n'.join(body) + '\n')
    subprocess.run(['lake', 'env', 'lean', '-DwarningAsError=true', source],
                   cwd=args.current.resolve(), check=True)
