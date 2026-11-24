import Fresh
open Editor Header ExistingLoad
open private Image Image.pool Image.strtab Image.ps Image.ss Image.metadata Image.load Image.placementReads Image.length Image.pointer Row.value image from Editor.Dynamic
deriving instance DecidableEq for Editor.Header.Area
deriving instance DecidableEq for Editor.Header.Entry

private instance : Decidable (Space src ps ss md old load len) := by
  have h : Space src ps ss md old load len ↔ _ := ⟨fun h =>
    And.intro h.loadKind <| And.intro h.readable <| And.intro h.inside <|
    And.intro h.address <| And.intro h.grows <| And.intro h.backed <|
    And.intro h.fileLimit <| And.intro h.addressLimit <|
    And.intro h.aligned <| And.intro h.free <| And.intro h.owner h.pages, by
      rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩; exact ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩⟩
  exact decidable_of_iff _ h.symm

def main (args : List String) : IO Unit := do
  for arg in args do
    let src ← IO.FS.readBinFile arg
    let v ← IO.ofExcept (image src)
    let (_,spans) ← IO.ofExcept (Image.placementReads v src)
    let pool := Image.pool v
    let name := "libfoo.so".toUTF8
    let fresh := pool ++ name.push 0
    let el := decide (Space src (Image.ps v) (Image.ss v) (Image.metadata v) (Image.strtab v) (Image.load v) fresh.size)
    let ws := assignments v src fresh
    let kept := preserves src spans ws
    let origin := (Image.strtab v).file
    let spec ← IO.ofExcept (tableSpec (src.extract 0 64) true)
    let end_ := origin.pos+fresh.size
    let missing := (List.range pool.size).all fun i => (StringPool.lookup pool i).toOption != some name
    let accepted := el && kept && (0 ∉ name.data) && missing && origin.bytes src == pool && origin.len == pool.size &&
      (fields v src fresh.size).all (fun (p,b) => p+b.size ≤ origin.pos || end_ ≤ p) &&
      64 ≤ src.size && spec.pos+spec.stride*spec.count ≤ src.size && ws.all (fun (p,b) => p+b.size ≤ src.size) &&
      preserves src [⟨0,64⟩,⟨spec.pos,spec.stride*spec.count⟩] ws
    let out := emit src ws
    let names := (Area.mk origin.pos fresh.size).bytes out
    let retained := (List.range pool.size).all fun i =>
      (StringPool.lookup pool i).toOption.all fun old => (StringPool.lookup names i).toOption == some old
    let pt := table out (out.extract 0 64) true
    let pt0 := table src (src.extract 0 64) true
    let pht := decide (pt.toOption = pt0.toOption)
    IO.println s!"{arg}: {pool.size} → {fresh.size} at {origin.pos}; space={el}, agree={kept}, all source facts={accepted}"
    if accepted then
      let reopened ← IO.ofExcept (image out)
      let st := Image.strtab reopened
      unless st.file.pos == origin.pos && st.va == (Image.strtab v).va && st.file.len == fresh.size &&
          Row.value (Image.length reopened) == fresh.size && Row.value (Image.pointer reopened) == st.va &&
          Image.pool reopened == fresh do throw <| IO.userError "elected pool or DYNAMIC size/VA differs"
      unless (StringPool.lookup names pool.size).toOption == some name && retained && pht do
        throw <| IO.userError "independent stage readback failed"
