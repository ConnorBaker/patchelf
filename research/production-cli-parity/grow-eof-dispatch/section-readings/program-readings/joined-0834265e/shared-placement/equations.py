"""Extract prior executable definitions from Git by name; insert no replacement algorithms."""
import re
def module(original):
    lines=['import Patchelf.Elf.GrowEOF','namespace Patchelf.Elf','open Layout']
    specs=[('growEOFWith','priorGrow','(pg : Option Nat) (e : ElfFile) (mask : Option (Array Bool)) (shared : Bool)','pg e mask shared'),
           ('growEOF','priorAuto','(e : ElfFile)','e'),
           ('growEOFWithMainBody','priorMain','(pg : Option Nat) (e : ElfFile) (i : Nat)','pg e i'),
           ('growEOFWithFreshPtLoad','priorFresh','(pg : Option Nat) (e : ElfFile)','pg e'),
           ('growEOFWithFreshPtLoadReloc','priorReloc','(pg : Option Nat) (e : ElfFile) (shared : Bool)','pg e shared')]
    proofs=[]
    for current,prior,args,application in specs:
        start=original.index('def '+current+' (')
        text=original[start:]
        stop=re.search(r'^\S',text[text.index('\n')+1:],re.M)
        end=text.index('\n')+1+stop.start()
        body=text[:end].strip().replace('def '+current+' ','def '+prior+' ',1)
        if current=='growEOF':
            body=body.replace('growEOFWith none e','priorGrow none e')
        theorem='same' if prior=='priorGrow' else 'same_'+prior
        lines.extend([body, f'theorem {theorem} {args} : {current} {application} = {prior} {application} := by rfl'])
        proofs.append(theorem)
    lines.append('end Patchelf.Elf')
    lines.extend('#print axioms Patchelf.Elf.'+p for p in proofs)
    return '\n\n'.join(lines)+'\n'
