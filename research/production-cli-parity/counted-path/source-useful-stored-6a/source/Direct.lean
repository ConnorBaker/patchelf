import Frame
import Patchelf.Elf.MappedPathSet
open Patchelf.Elf ClassView MappedPathSet StoredNeeded
namespace CountedStored
set_option maxHeartbeats 800000
attribute [local irreducible] prepare pools pathNameSource assignPathIndices spellingIndex

def originals (source : PathNameSource) (raw : ByteArray) (entries : List (PathNameRole × Span)) :
    Except String Words := do
  let mut words := []
  for (role,area) in entries do
    let some index := spellingIndex role.pool raw (roleNames source role false) |
      throw "no safe counted spelling"
    words := (⟨area.pos+index,raw.size+1⟩,raw.push 0)::words
  return words

def elected (p : Plan) (raw : ByteArray) : Except String (Array PathIndex) :=
  p.sites.mapM fun site => do
    let some index := (List.range site.pool.bytes.size).find? (fun i =>
      site.pool.bytes.extract i (i+raw.size+1) == raw.push 0) |
        throw "counted spelling not present in selected pool"
    pure {site with old := index}

theorem direct {writes : Words} (read : pathNameSource src = .ok (some s))
    (admit : (supported s && bounded s) = true)
    (origins : pools src s = .ok entries)
    (claims : originals s raw entries = .ok writes)
    (firstPlan : prepare src s (if force then 15 else 29) false = .ok p₀)
    (license : Licensed src writes p₀.reads)
    (originalBytes : Licensed src writes [⟨0,src.size⟩])
    (lastPlan : prepare src s (if force then 15 else 29) true false = .ok p)
    (sitesRead : elected p raw = .ok sites) (first : sites[0]? = some site)
    (assigned : PathIndex.Resources p.format src (raw.extract 0 (raw.data.findIdx (· == 0)))
      sites (fun _ => true) picked p.fixed p.reads) :
    rawSpelling src s raw force = .ok (emit src (PathIndex.words p.format picked ++ p.fixed)) := by
  have unchanged := initialWrite src writes p₀.reads license originalBytes
  have finish := assignPathIndices_useful (linked := site.field) (initial := site.old) assigned
  unfold rawSpelling
  simp only [admit,need,ite_true,origins,bind,Except.bind,pure,Except.pure]
  unfold originals at claims
  simp only [bind,Except.bind,pure,Except.pure] at claims
  unfold elected at sitesRead
  split at claims
  · contradiction
  · rename_i result loop
    cases claims
    split
    · rename_i e h
      have hbad : Except.error e = Except.ok writes := h.symm.trans loop
      contradiction
    · rename_i r h
      have hyes : Except.ok r = Except.ok writes := h.symm.trans loop
      obtain rfl := Except.ok.inj hyes
      simp only [firstPlan,unchanged,read,lastPlan]
      split
      · rename_i e h
        have hbad : Except.error e = Except.ok sites := h.symm.trans sitesRead
        contradiction
      · rename_i rs h
        obtain rfl := Except.ok.inj (h.symm.trans sitesRead)
        simp only [first,finish]
end CountedStored
#print axioms CountedStored.direct
