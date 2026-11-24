"""Replace the two generic post-geometry checks in the generated public source stage."""
from pathlib import Path
import sys

stage = Path(sys.argv[1]) / 'SourceStage.lean'
text = stage.read_text()
old = '  let ⟨fresh,geom,stored⟩ ← TableTransport.structural src ws table v pool old good'
start = text.index(old)
end = text.index('  have reread', start)
numeric = '''  let ⟨fresh,sourceRows,⟨geom,stored,_,shape⟩⟩ ← TableTransport.structuralRows src ws table v pool old good
  let ⟨dynamic⟩ ← dynamicFromSource src v fresh (rs.takeWhile Origin.isDynamic) old new c.index pool.size sourceRows shape
  let ⟨numeric⟩ ← Origin.numericFromSource src ws fresh rs old new c.index dynamic
  have names := chosenNames c hr (stored.trans chosen) (numeric.trans (congrArg Except.ok (by rw [List.map_map]; exact List.map_congr_left (fun _ _ => rfl)))) roles changed
'''
text = text[:start] + numeric + text[end:]
start = text.index('  let ⟨os,oldObj⟩ ← acquire (Image.dynamicObjects v src)')
end = text.index('  have keeps', start)
text = text[:start] + '  let ⟨os,oldObj,obj⟩ ← objectFrame src ws v fresh\n' + text[end:]
stage.write_text('import ObjectFrame\nimport SourceOperands\nimport DynamicSource\n' + text)
