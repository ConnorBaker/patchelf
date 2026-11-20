import AdapterRows
import TypedAppend
open Patchelf.Elf Patchelf.Elf.Adapter
namespace FixedOrigin.GrowingNames.Transport
private theorem optionFin {x y : Option (Fin n)} (h : x.map Fin.val = y.map Fin.val) : x = y := by
  cases x <;> cases y <;> simp_all [Fin.ext_iff]
private theorem arrayFin {x y : Array (Fin n)} (h : x.map Fin.val = y.map Fin.val) : x = y := by
  apply Array.ext
  · simpa using congrArg Array.size h
  · intro i ix iy
    apply Fin.ext
    exact (Option.some.inj (by simpa [Array.getElem?_map,ix,iy] using congrArg (·[i]?) h))
private def expect (p : Prop) [Decidable p] (msg : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error msg

private def witness (x : Option α) (msg : String) : Except String {a // x = some a} :=
  match x with
  | none => .error msg
  | some a => .ok ⟨a,rfl⟩

private theorem matchDynamic (a b : DynamicSection pool)
    (p : a.needed.map Fin.val = b.needed.map Fin.val)
    (r : a.rpath.map Fin.val = b.rpath.map Fin.val)
    (u : a.runpath.map Fin.val = b.runpath.map Fin.val)
    (s : a.soname.map Fin.val = b.soname.map Fin.val) (f : a.flags1 = b.flags1) (d : a.debug = b.debug) :
    a = b := by
  cases a; cases b
  exact (DynamicSection.mk.injEq ..).mpr ⟨arrayFin p,optionFin r,optionFin u,optionFin s,f,d⟩

private local instance : DecidableEq DynEntry := fun a b =>
  decidable_of_iff (a.tag=b.tag ∧ a.value=b.value) (by cases a; cases b; simp)
def growthRows (e : ElfFile) (tv : ValidElfFile) (path : ByteArray) (lo hi : Nat) :
    Except String {raw // e.dynamic = some raw ∧
      (toElfFile e (replacePathAt tv false path (some (lo,hi)))).dynamic =
        some (raw.map (retagValue tv.dynstr.size.toUInt64))} := do
  let ⟨raw,orig⟩ ← witness e.dynamic "no original dynamic"
  let ⟨d,present⟩ ← witness tv.dynamic "no original typed table"
  let ⟨oldOff,run⟩ ← witness d.runpath "no original RUNPATH"
  let t := replacePathAt tv false path (some (lo,hi))
  let scrub := rewritePathRange tv.dynstr.bytes lo hi path
  let ⟨scope⟩ ← expect (tv.dynstr.size ≠ 0 ∧ lo < tv.dynstr.size ∧ hi-lo < path.size ∧
    (StringTable.mk scrub).WellFormed ∧ scrub.size = tv.dynstr.size) "unsupported original slot"
  let ⟨canonical⟩ ← expect (d.rpath = none ∧ d.needed.size ≤ (raw.foldl (patchStep d) (patchInit _)).typedNeededIdx ∧
    patchDynamicEntries raw d = raw) "original typed table normalization"
  let ⟨pool,pathNew,noR,fields⟩ := append_growth tv path lo hi scope.1 scope.2.1 scope.2.2.1 scope.2.2.2.1 scope.2.2.2.2 d present
  let ⟨td,ht⟩ ← witness t.dynamic "missing typed growing table"
  let ⟨off,ho⟩ ← witness td.runpath "missing typed growing index"
  have hOff : off.val = tv.dynstr.size := by change (t.dynamic.bind _).map _ = _ at pathNew; simpa [ht,ho] using pathNew
  have hRp : td.rpath = none := by change (t.dynamic.bind _).isNone = true at noR; simpa [ht] using noR
  have retained : td.needed.map Fin.val = d.needed.map Fin.val ∧ td.soname.map Fin.val = d.soname.map Fin.val ∧
      td.flags1 = d.flags1 ∧ td.debug = d.debug := by change t.dynamic.map _ = _ at fields; simpa [ht] using fields
  have grow : tv.dynstr.size ≤ t.dynstr.size := by have lim := off.isLt; omega
  let knew := (d.rebase grow).setRpathTag false off
  have same : td = knew := by
    apply matchDynamic
    · simpa [knew,DynamicSection.rebase,DynamicSection.setRpathTag,Array.map_map,Function.comp_def] using retained.1
    · simp [knew,DynamicSection.setRpathTag,hRp]
    · simp [knew,DynamicSection.setRpathTag,ho]
    · simpa [knew,DynamicSection.rebase,DynamicSection.setRpathTag,Option.map_map,Function.comp_def] using retained.2.1
    · exact retained.2.2.1
    · exact retained.2.2.2
  let ⟨out⟩ ← adapterRows e t raw td ht orig
  return ⟨raw,orig,by
    rw [out,same,patchRun raw d grow off canonical.1 oldOff run canonical.2.1,canonical.2.2,hOff]⟩
end FixedOrigin.GrowingNames.Transport
#print axioms FixedOrigin.GrowingNames.Transport.growthRows
