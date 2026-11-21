import FittingPublic
open Patchelf.Elf ClassView StoredNeeded Patchelf.Research.Soname MipsStationary
open Patchelf.Elf.ClassView.Staged (prepareAt)
def withoutLicense (src req : ByteArray) : Except String Bool := do
  let ⟨v,hv⟩ ← marked (view src)
  let ⟨refs,_hr⟩ ← marked (v.dynamicStrings src)
  let ⟨_path⟩ ← demand (refs.any (fun (t,_) => t == 15 || t == 29) = true) "source path"
  let ⟨old,_hs⟩ ← marked (v.stringRoles src)
  let ⟨plan,_h⟩ ← marked (prepareAt src req true none true v (fun _ => .ok refs) (fun _ => .ok old))
  let ⟨p,_present⟩ ← stored plan
  let ⟨_mode⟩ ← demand (p.mips = true ∧ p.shared = false ∧ p.writable = true ∧
      p.alternatives = false ∧ p.definitions.isNone = true ∧ p.tag = 15) "stationary MIPS"
  let ⟨rs,_hrs⟩ ← marked (mipsFitReads p.view src p.dynamic p.pool p.window)
  let patch := rewritePathRange (p.window.bytes src) 0 p.length req
  let reads := rs.filter (fun r : Span => r.overlaps p.window)
  let ws := [(p.window,patch)]
  let ⟨area,_⟩ ← readRoles src req v hv old p.start p.length
  let ⟨_span⟩ ← demand (p.window = Span.mk (area.pos+p.start) (p.length+1)) "slot coordinates"
  let ⟨_fit⟩ ← demand (req.size ≤ p.length) "fitting width"
  let ⟨_sourceRoles⟩ ← demand (old = p.roles) "source role schedule"
  pure (decide (Licensed src ws reads))

def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let req := "$ORIGIN/libs".toUTF8
    let complete := (MipsStationary.qualify src req 4096).map fun _ => true
    IO.println s!"{System.FilePath.fileName file} complete {repr complete} other resource premises {repr (withoutLicense src req)}"
