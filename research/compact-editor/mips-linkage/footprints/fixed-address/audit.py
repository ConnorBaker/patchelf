"""Make a proof-local copy of both definitions and abstract their changed call sites."""
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
old = (root / 'prior.lean').read_text()
new = (root / 'editor/Editor/Dynamic.lean').read_text()
names = ['alphaPLT', 'classicPLT', 'itaniumPLT', 'relocations', 'operands', 'relocationReads', 'memorySupport']


def definition(source, name):
    start = re.search(rf'^(?:private )?def (?:Image\.)?{name} ', source, re.M).start()
    return source[start:source.index('\n\n', start)]


def prior(name):
    body = definition(old, name)
    for fn in names[3:]:
        renamed = 'prior' + fn[0].upper() + fn[1:]
        pieces = re.split(r'("[^"\n]*")', body)
        body = ''.join(piece if i % 2 else re.sub(rf'\b{fn}\b', renamed, piece)
                       for i, piece in enumerate(pieces))
    return body


def abstract(name, *changes):
    body = definition(new, name)
    for source, replacement in changes:
        assert source in body
        body = body.replace(source, replacement)
    return body


relocation_type = 'Image → ByteArray → Nat → Bool → List Nat → (Nat → E Area) → E MemorySupport'
relocations = abstract('relocations',
    ('Image.relocations (v', 'usingRelocs (profile : Image → ByteArray → Nat → Bool) (v'),
    ('v.fixedPLT b', 'profile v b'))
operands = abstract('operands',
    ('Image.operands (v', f'usingOperands (eligible : Image → ByteArray → Nat → Bool → Bool) (relocs : {relocation_type}) (v'),
    ('emptyPpc64 || v.fixedPLT b machine', 'eligible v b machine emptyPpc64'),
    ('v.relocations b symbols false []', 'relocs v b symbols false [] (fun va => pure ⟨va,1⟩)'))
reads = abstract('relocationReads',
    ('Image.relocationReads (v', f'usingReads (relocs : {relocation_type}) (v'),
    ('v.relocations src', 'relocs v src'))
memory = abstract('memorySupport',
    ('def memorySupport ', 'private def usingMemory (read : Image → ByteArray → List Nat → Bool → List Area → E MemorySupport) '),
    ('v.relocationReads src', 'read v src'))
parts = [*map(prior, names), relocations, operands, reads, memory, (root/'equations').read_text()]
assert new.count('def protectedMemory ') == 1
review = new.replace('def protectedMemory ', '\n\n'.join(parts) + '\n\ndef protectedMemory ', 1)
(root/'editor/Review.lean').write_text(review)
