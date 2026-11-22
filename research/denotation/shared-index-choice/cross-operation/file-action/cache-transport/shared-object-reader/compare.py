"""Bind six reflexivity witnesses to the exact old definitions from the verified parent."""
from pathlib import Path

def between(text,start,end): return text[text.index(start):text.index(end,text.index(start))].strip()

def source(old_product,old_proof):
    c=(old_product/'Patchelf/Elf/ClassObjects.lean').read_text()
    p=(old_product/'Patchelf/Elf/PackageObjectReads.lean').read_text()
    r=(old_proof/'ObjectReads.lean').read_text()
    e=(old_proof/'ErasedObjects.lean').read_text()
    literals=[between(c,'def objectRowsAt ','def objectRows '),
              between(c,'def objectLocationsAt ','def objectLocationsWith '),
              between(p,'def packageObjectReads ','def PackageObjectReads.frame'),
              between(r,'def rows ','abbrev nominal'),
              between(e,'private def describe ','def fromOriginal ').replace('private def','def',1)]
    pairs=[('objectRowsAt','objectRowsAt'),('objectLocationsAt','objectLocationsAt'),
           ('packageObjectReads','packageObjectReads'),('rows','objectRowsReading'),
           ('locations','objectLocationsReading'),('describe','describePackageObjects')]
    laws=[f'theorem {a}_eq : @{a} = @Patchelf.Elf.ClassView.{b} := rfl' for a,b in pairs]
    return ('import Patchelf.Elf.PackageObjectReads\nopen Patchelf.Elf ClassView\nnamespace ComparedReaders\n'+
            '\n\n'.join(literals)+'\n\n'+'\n'.join(laws)+'\nend ComparedReaders\n')
