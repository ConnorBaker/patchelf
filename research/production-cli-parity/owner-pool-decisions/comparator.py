from pathlib import Path
import subprocess,sys,re
base='4a467e7fd61ac6c7df87a3e1ff39b3d6fb9441c3'
def original(p):return subprocess.check_output(['git','show',f'{base}:lean/Patchelf/Elf/{p}.lean'],text=True)
e=original('ElfFile');v=original('Validate')
def fragment(s,start,end):return s[s.index(start):s.index(end,s.index(start))].strip()
insts=[fragment(e,'instance (e : ElfFile) : Decidable e.dynamicTerminated','/-- `.dynamic` (if any) has every'),fragment(e,'instance (e : ElfFile) (pool : Option StringTable) : Decidable (e.dynamicStringRefsValid','/-- Combined predicate'),fragment(e,'instance (e : ElfFile) (pool : Option StringTable) : Decidable (e.dynamicWellFormed','/-- A zero'),fragment(e,'instance (e : ElfFile) (pool : Option StringTable) : Decidable (e.dynsymNamesInBounds','/-- Predicate:'),fragment(e,'instance (e : ElfFile) (dynamicPool symbolPool : Option StringTable) :','/-! ## IsLoadable')]
old='\n\n'.join('local '+x for x in insts[:-1])
old+='\n\n'+insts[-1].replace('instance (e','local instance previousValid (e',1)
old+='\n\n'+fragment(v,'def validateElfFile (','/-- Top-level:')
old+='\n\n'+fragment(v,'def validateBytesAtPools (','/-- Decidable predicate:')
print('import Patchelf.Elf.Validate\nnamespace Patchelf.Elf.ElfFile.Previous\n'+old)
print('''
end Patchelf.Elf.ElfFile.Previous
namespace Patchelf.Elf
theorem validatePrevious (e : ElfFile) (preserve : Bool) (d s : Option StringTable) :
    ElfFile.Previous.validateElfFile e preserve d s = validateElfFile e preserve d s := by
  have h : ElfFile.Previous.previousValid e d s = (inferInstance : Decidable (e.IsValid d s)) :=
    Subsingleton.elim _ _
  unfold ElfFile.Previous.validateElfFile validateElfFile
  rw [h]
  rfl'

theorem validatePoolsPrevious (bs : ByteArray) (d s : Nat) :
    ElfFile.Previous.validateBytesAtPools bs d s = validateBytesAtPools bs d s := by
  simp only [ElfFile.Previous.validateBytesAtPools, validateBytesAtPools, validatePrevious]
  rfl'
#print axioms validatePoolsPrevious
end Patchelf.Elf''')
