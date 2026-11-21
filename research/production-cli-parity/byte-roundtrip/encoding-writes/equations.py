"""Bind the comparison to the literal old bodies (including its section skip election)."""
import re

def previous(splice,encoder):
    def definition(text, name):
        start=text.index('def '+name+' (')
        end=text.index('\n\n',start)
        return text[start:end]
    s=definition(splice,'splice').replace('def splice ','def previousSplice ')
    step=definition(encoder,'sectionFoldStep').replace('sectionFoldStep','previousStep').replace('else splice','else previousSplice')
    body=definition(encoder,'encodeBody').replace('encodeBody','previousBody').replace('splice ','previousSplice ').replace('sectionFoldStep','previousStep')
    return '\n\n'.join(['import Patchelf.Elf.ByteRoundtrip','namespace Patchelf.Elf','open Writer Encoder Layout',s,step,body,'''theorem sameSplice : splice = previousSplice := by
  funext b off payload
  exact splice_eq b off payload

theorem sameStep : sectionFoldStep = previousStep := by
  unfold sectionFoldStep sectionWrite previousStep
  rw [sameSplice]

theorem sameBody (e : ElfFile) : encodeBody e = previousBody e := by
  rw [encodeBody_eq]; unfold previousBody
  rw [sameSplice, sameStep]

end Patchelf.Elf

#print axioms Patchelf.Elf.sameBody
#print axioms Patchelf.Elf.readU8_encodeBody
#print axioms Patchelf.Elf.readU8_lastSection'''])+'\n'
