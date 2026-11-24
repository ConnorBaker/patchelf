"""Materialize the comparison module with the original selection and file transformer from Git."""
import subprocess
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
base = 'c653274db5ad91c123de0bff535945066ad2c82b'
source = subprocess.check_output(['git', '-C', here, 'show', f'{base}:editor/Editor/Dynamic.lean'], text=True)
def between(start, end):
    return source[source.index(start):source.index(end, source.index(start))]
selection = between('private def decisions', 'def keepName').replace('def removeEntries (', 'private def removeEntries (')
deletion = '\n'.join((between('private theorem removeEntries_kept', 'private def compactFiltered'),
                      between('def Removed ', '/-- These are the only bytes'),
                      between('def removeChecked ', 'theorem remove_reads ')))
comparison = (here/'Equivalence.lean.in').read_text()
for marker, body in [('-- ORIGINAL SELECTION', selection), ('-- ORIGINAL DELETION', deletion)]:
    for old, new in [('removeEntries_kept','before_kept'), ('removeEntries','beforeEntries'),
                     ('decisions','beforeDecisions'), ('removeChecked','beforeChecked'),
                     ('Removed','BeforeRemoved'), ('def remove (','def before (')]:
        body = body.replace(old, new)
    for variable in ['v', 'fresh']:
        for field in ['values', 'references', 'ps']:
            body = body.replace(f'{variable}.{field}', f'(Image.{field} {variable})')
    comparison = comparison.replace(marker + '\n\n', body + ('\n' if marker == '-- ORIGINAL DELETION' else ''))
Path(sys.argv[1]).write_text(comparison)
