import Connect
import PngPlacement
open Editor Header Dynamic CachedSource
private def pngPlacement (src desc : ByteArray) : ReusedCache.Placement src desc := fun ps ss pt st m rs => do
  let body := ResolutionNote.encode (format src) desc
  let ⟨permit⟩ ← PngPlacement.resource src body.size ps ss [⟨0,(format src).headerSize⟩,pt,st] m rs
  return ⟨(524904,524904,PngPlacement.assignment src body),permit.choice body rfl⟩

/-- Forecast the quiet flagged SHRINK and BUILD from the cached file and separate provider observations. -/
def CachedSource.png (src : ByteArray) (allowed : String) (eligible hint readable : ByteArray → Bool) :=
  connect (m := Id) src allowed eligible () hint readable pngPlacement
