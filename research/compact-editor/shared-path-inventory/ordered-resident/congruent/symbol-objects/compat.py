from pathlib import Path
import sys
old,new,out=map(Path,sys.argv[1:])
old=old.read_text()
prefix=old[old.index('  let ⟨bounded⟩',old.index('def predicted (')):old.index('  let ⟨.ok g,shape⟩')]
p=new.read_text()
assert old[old.index("  let ⟨.ok g,shape⟩"):].strip()==p[p.index("  let ⟨.ok g,shape⟩"):].strip()
signature="(src : ByteArray) (ws : Writes) (k : Witness (readDirectory (emit src ws)) → Option α)"
oldUse="private def priorPrefix "+signature+" : Option α := do\n"+prefix+"  k ⟨tables,dir⟩\n"
out.write_text(p[:p.index('end Wheel')]+oldUse+"\ntheorem samePrefix "+signature+" :\n    (projectedDirectory src ws >>= k) = priorPrefix src ws k := by\n  simp only [projectedDirectory,priorPrefix,bind_assoc,pure_bind]\n#print axioms samePrefix\nend Wheel\n")
