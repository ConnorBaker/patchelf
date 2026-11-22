import SymbolShape
open Patchelf Elf ClassView MappedPathSet PoolSource I386Image SourceReads FixedOrigin.GrowingNames
namespace OrdinaryNames
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
private def decoder (a : Vector) (f : Format) (b p : ByteArray) : PoolSource.E Vector :=
  Subtype.val <$> checked a f b p
private theorem decoded {a f b p ys} (h : decoder a f b p=.ok ys) :
    StoredRunpath.names f b p=.ok ys ∧ ys=byCount a ys.size := by
  unfold decoder at h;cases e : checked a f b p with
  | error err => rw [e] at h; contradiction
  | ok witness => rw [e] at h; cases h; exact witness.property

private def originalNames (anchor : Vector) (s : PathNameSource) : PathSymbolNames :=
  let fromCounts := fun (g : DeclaredSymbolNames) => g.map (fun xs => byCount anchor xs.size)
  (fromCounts s.symbols,s.worlds.map fun (p,rs) => (p,rs.map (fun r => fromCounts r.symbols)))
private theorem sizes (a : Vector) (s : PathNameSource) (g : Groups (fun ys => ys=byCount a ys.size) s) :
    s.meaning.symbols=originalNames a s := by
  have each (xs : DeclaredSymbolNames) (p : Group (fun ys => ys=byCount a ys.size) xs) :
      xs=xs.map (fun ys => byCount a ys.size) := by
    conv => lhs; rw [←Array.map_id (xs:=xs)]
    apply Array.map_congr_left; exact p
  apply Prod.ext (each _ g.1); apply List.map_congr_left; rintro ⟨page,rs⟩ hw
  apply congrArg (Prod.mk page);apply List.map_congr_left; intro r hr; exact each _ (g.2 _ hw _ hr)

def reopen (r : Moved.Image src) :
    PoolSource.E {t // pathNameSource r.clean=.ok (some t) ∧ t.meaning.symbols=r.before.meaning.symbols} := do
  let anchor := r.before.symbols[0]?.getD #[]
  let f := r.before.view.format
  let m := r.model f
  let ⟨frame⟩ ← m.enroll
  have parsed : view r.clean=.ok m.v := r.modelOut _ ▸ m.parsed frame
  let b := r.file
  let ⟨g,hid⟩ ← getRead (identify (b.window ⟨0,16⟩))
  let ⟨same⟩ ← demand (g=f) "projected format"
  let ⟨ok⟩ ← demand (Staged.excluded b f=false) "projected machine or class"
  let rd := adapter b m.v f
  let ⟨some t,h⟩ ← getRead (coreWith (decoder anchor) m.v f b.size rd) | throw "missing name roles"
  have traced := shape_core _ _ (fun _ _ _ ys seen => (decoded seen).2) m.v f b.size rd _ h t rfl
  let ⟨shape⟩ ← demand (originalNames anchor t=r.before.meaning.symbols) "ordered original symbol prefixes or counts differ"
  have read := refine_core (decoder anchor) StoredRunpath.names
    (fun _ _ _ ys got => (decoded got).1) m.v f b.size rd _ h
  have id := hid.trans (congrArg Except.ok same)
  have source : pathNameSource r.clean=.ok (some t) := by
    simp only [core_with,rd,b,r.fileActual,adapter_actual] at read id ok
    exact (actual_core id (show eligible f r.clean=false from ok) parsed).trans read
  return ⟨t,source,(sizes _ t traced).trans shape⟩
end OrdinaryNames
#print axioms OrdinaryNames.reopen
