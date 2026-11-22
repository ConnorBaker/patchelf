"""Recover comparison definitions from the exact two versions of the caller."""
import re
from pathlib import Path

def declaration(text, name):
    start = text.index('def '+name+' ')
    return text[start:text.index('\n\n', start)]

def generate(work, original, replacement):
    namespace = '\nnamespace Patchelf.CLI\nopen Patchelf Elf\n'
    end = 'end Patchelf.CLI\n'
    old = declaration(original,'flagBytes').replace('def flagBytes','def priorFlagBytes',1)
    (work/'Historical.lean').write_text('import Patchelf.CLI.Flags'+namespace+old+'\n'+end)
    guards = []
    for name in ['checkPathRoles','checkPublishedRoles']:
        body = declaration(replacement,name).replace('def '+name,'def '+name+'K',1)
        body = body.replace(' : Except String Unit := do',' {α : Type} (k : Unit → Except String α) : Except String α := do',1)
        assert body.endswith('  return ()')
        guards.append(body.removesuffix('  return ()')+'  k ()')
    runner = declaration(replacement,'flagBytes').replace('def flagBytes','def cps',1)
    start,rest = runner.split('  checkPathRoles a opts input out reached\n',1)
    middle,finish = rest.split('  checkPublishedRoles a opts input placed out roleGoal enrolled demands\n')
    assert finish=='  return out'
    runner = (start+'  checkPathRolesK a opts input out reached fun _ => do\n'+
              '\n'.join('  '+line for line in middle.splitlines())+'\n'+
              '    checkPublishedRolesK a opts input placed out roleGoal enrolled demands fun _ => pure out')
    signature = runner.split(' : Except String ByteArray := do')[0].replace('def cps','theorem atCps')
    args = 'a opts input out roleGoal enrolled reached'
    (work/'Cps.lean').write_text('import Historical'+namespace+'\n\n'.join(guards+[runner])+'\n'+
        signature+' : priorFlagBytes '+args+' = cps '+args+' := by rfl\n'+end)
    out = 'import Complete'+namespace+'theorem equivalentFlags : @priorFlagBytes = @flagBytes := by\n  funext '+(
        'a opts src out roles enrolled reached; exact flagBytes_all a opts src out roles enrolled reached\n')
    for name,call,law in [('pathBytes','flagBytes','equivalentFlags'),('publishFlagFile','flagBytes','equivalentFlags'),
                          ('pathOrNeededBytes','pathBytes','equivalentPathBytes')]:
        cap=name[0].upper()+name[1:]
        source=declaration(original,name)
        assert source==declaration(replacement,name)
        callOld='prior'+call[0].upper()+call[1:]
        out+=re.sub(r'\b'+call+r'\b',callOld,source.replace('def '+name,'def prior'+cap,1))+'\n'
        out+=f'theorem equivalent{cap} : @prior{cap} = @{name} := by\n  unfold prior{cap} {name}\n  simp only [{law}] <;> rfl\n'
    (work/'Public.lean').write_text(out+end+'#print axioms Patchelf.CLI.equivalentPathOrNeededBytes\n')
