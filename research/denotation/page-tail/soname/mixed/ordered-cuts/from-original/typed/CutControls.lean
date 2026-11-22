import VerifiedCut
open Patchelf Elf ClassView MappedPathSet Encoder OriginalField
namespace CutValidity

/-- A non-NULL row inserted after the terminator is the new last row. -/
theorem past_end {xs : Array DynEntry} {d : DynEntry} (active : d.tag≠.null) :
    ¬Terminal (xs.insertIdxIfInBounds xs.size d) := by
  rw [Array.insertIdxIfInBounds,dif_pos (Nat.le_refl _)]
  intro ⟨_,last,_⟩
  simp only [Array.size_insertIdx,Nat.add_sub_cancel,Array.getElem_insertIdx_self] at last
  exact active last
end CutValidity

def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    for text in ["sampled","x","/root/longer/relocated/path","$ORIGIN/../lib/long-directory-name",
        String.ofList (List.replicate 255 'x'),String.ofList (List.replicate 256 'x'),String.ofList (List.replicate 257 'x')] do
      let raw := text.toUTF8
      match VerifiedCut.qualify src raw with
      | .error e => IO.println s!"{file} {raw.size} rejected {e}"
      | .ok ⟨c,_⟩ =>
        let t := c.image
        let some d := t.dynamicIdx | throw (IO.userError "missing DYNAMIC index")
        let some rs := t.dynamic | throw (IO.userError "missing DYNAMIC rows")
        let some path := rs[c.cut]? | throw (IO.userError "missing selected entry")
        let reads := (relativeReads c.area c.reads).eraseDups
        let cells := reads.flatMap fun r => (List.range r.len).map fun j => c.area.pos+r.pos+j
        unless cells.length>0 do throw (IO.userError "no active byte in DYNAMIC")
        let keep := rs.eraseIdxIfInBounds c.cut
        let mut valid : Array Nat := #[]
        let mut both : Array Nat := #[]
        for k in [:keep.size+1] do
          let x := t.updateSectionContent d (.dynamic (keep.insertIdxIfInBounds k path))
          if decide x.IsValid then
            valid := valid.push k
            let out := encodeBody x
            if cells.all (fun j => out[j]?==src[j]?) then both := both.push k
        IO.println s!"{file} {raw.size} accepted cut={c.cut} rows={rs.size} path={path.tag.encodeU64}:{path.value} enrolled-visits={cells.length} distinct-bytes={cells.eraseDups.length} valid={valid} valid+same-physical-bytes={both}"
#print axioms CutValidity.past_end
