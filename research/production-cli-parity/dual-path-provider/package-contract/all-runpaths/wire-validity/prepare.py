"""Materialize earlier checked lemmas with their required imports in the replay work directory."""
import subprocess
import sys
from pathlib import Path

repo = Path(sys.argv[1])
product = '027bebb8545be85dd5e7c0b4a9b3732ae0ca28e6'
retag = '63d4bc04c77dbd740b425044ab1554aad0472910'
old = '912e9c71f720acba80fd6ded84fa51b76ca7d18b'
research = 'research/production-cli-parity'

def blob(pin, path):
    return subprocess.check_output(['git', '-C', repo, 'show', f'{pin}:{path}'], text=True)

def write(module, text):
    Path(module + '.lean').write_text(text)

def between(text, start, end):
    return text[text.index(start):text.index(end, text.index(start))]

patch = 'research/lean-api-audits/ordered-edit-observation/retag/validity/GrowEOF.lean.patch'
write('GrowEOF', blob(old, 'lean/Patchelf/Elf/GrowEOF.lean'))
revised = subprocess.check_output(['patch', '--silent', '-o', '-', 'GrowEOF.lean'],
    input=blob('43823a24c', patch), text=True)
write('Core', 'import Patchelf.Elf.GrowEOF\nnamespace Patchelf.Elf\nopen Layout\n'
      + between(revised, 'theorem ElfFile.valid_dynamicRows', 'theorem ElfFile.valid_mapDynamicReads')
      + '\nend Patchelf.Elf')

shape = blob(retag, research + '/path-version-needs/fitting-source-choice/mode-source/public/'
             'joined-f8-bound-slot/shared-shape/source/ShapeUpdate.lean')
shape = shape.replace('import Patchelf.CLI.Flags', 'import Patchelf.Elf.GrowEOF').replace(' Patchelf.CLI\n', '\n')
write('ShapeUpdate', shape.replace(between(shape, 'theorem ShapeUpdate.layout', 'theorem ShapeUpdate.programs'), ''))

frame = research + '/nix-occupied-version-slot/interior-application/table-placement/original-gap/source/'
write('NativeHeaderFrame', blob('1cb912e81', frame + 'NativeHeaderFrame.lean'))
section = between(blob('1cb912e81', frame + 'FillProof.lean'), 'private theorem sectionFrame ', 'private theorem sectionsFrame ')
write('SectionFrame', 'import Patchelf.Elf.Schemas\nopen Patchelf.Elf\n'
      + section.replace('private theorem sectionFrame', 'theorem sectionFrame'))

congruence = between(blob(product, 'lean/Patchelf/Elf/ByteRoundtrip.lean'),
                     'theorem decodeDynamicLoop_congr', '/-! ## .dynamic section discharge')
write('RowsCongruent', 'import Patchelf.Elf.Parser\nnamespace Patchelf.Elf\nopen Layout\n'
      + congruence + 'end Patchelf.Elf\n')
write('DecodedFrame', blob(retag, research + '/path-insertion/validation/DecodedFrame.lean')
      .replace('Patchelf.Elf.ByteRoundtrip', 'RowsCongruent'))
