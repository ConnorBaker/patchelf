from pathlib import Path
p=Path('ablation/editor/Main.lean')
s=p.read_text()
s=s.replace('  let changePath := c.shrink || c.removePath || c.setPath.isSome || c.addPath.isSome\n','')
s=s.replace('  let selected (names : Dynamic.Names) tag := names.filterMap fun (t,s) => if t == tag then some s else none\n','')
a=s.index('  let check := !c.shrink')
b=s.index('  let dependencies :=',a)
s=s[:a]+s[b:]
s=s.replace('(pathOutput != b || replaced != beforeReplace)','replaced != beforeReplace')
a=s.index('  if check && paths.isSome then')
b=s.index('  return if publish',a)
p.write_text(s[:a]+s[b:])
p=Path('ablation/editor/proofs/Remain.lean')
s=(p.parent/'Audit.lean').read_text()
a=s.index('open Lean in')
imports=['SourceFile','Published','FlagFile','ClearedWord','Editor.TerminalRow','NoSort','ClearFile','Warning','AbiFile']
s=''.join('import '+m+'\n' for m in imports)+'import Lean\n'+s[a:]
s=s[:s.index('  let mut types :=')]
s=s.replace('    ``FirstProvider.first_shrink,\n','')
a=s.index(', ``firstPathCommand')
b=s.index(' do\n',a)
s=s[:a]+', ``Resident.sourceFile]'+s[b:]
p.write_text(s)
