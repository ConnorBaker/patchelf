import Connect
import LengthPlacement
open Editor Header Dynamic CachedSource
private def pngPlacement (src desc : ByteArray) : ReusedCache.Placement src desc := fun ps ss pt st m rs => do
  let body := ResolutionNote.encode (format src) desc
  let p ← LengthPlacement.resource src body.size ps ss [⟨0,(format src).headerSize⟩,pt,st] m rs
  return ⟨(p.layout.pos,p.layout.va,p.layout.writes src.size body),p.choice body rfl⟩

def CachedSource.png (src : ByteArray) (allowed : String) (eligible hint readable : ByteArray → Bool) :=
  connect (m := Id) src allowed eligible () hint readable pngPlacement
