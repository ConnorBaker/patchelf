import RoleSource
open Patchelf Elf CLI ClassView StoredNeeded I386Image
namespace CacheRetry
structure Nominal (v : View) (bs : ByteArray) (rows : Array (Nat × Nat)) (raw : ByteArray) where
  dyn : ClassView.Section
  pool : ClassView.Section
  dynamic : v.section bs ".dynamic"=.ok dyn
  strings : v.section bs ".dynstr"=.ok pool
  kinds : dyn.kind=6 ∧ pool.kind=3 ∧ (v.sections[dyn.link]? ==some pool)=true
  table : v.format.rows bs dyn.file=.ok rows
  payload : pool.file.bytes bs=raw

def nominal (p : Model) (f : p.Frame) (w : Geometry p) (rows : Array (Nat × Nat))
    (seen : p.v.activeRuntimeRows p.out w.ext.pos w.ext.len (some w.pages)=.ok rows) :
    Except String (Nominal p.v p.out rows p.move.payload) := do
  let ⟨names,lookup⟩ ← p.namesAt f
  let pick := fun (k : String) => p.v.sections.find? (fun s => (StringTable.mk names).lookup s.name == some k.toUTF8)
  let ⟨dyn,d⟩ ← takeOpt (pick ".dynamic") "no projected .dynamic"
  let ⟨pool,k⟩ ← takeOpt (pick ".dynstr") "no projected .dynstr"
  let ⟨sections⟩ ← demand (dyn.kind=6 ∧ pool.kind=3 ∧ (p.v.sections[dyn.link]? == some pool)=true ∧ pool.file=⟨p.move.file.pos,p.move.payload.size⟩)
    "linked string section election differs"
  let ⟨a,origin,_⟩ ← p.origin f w w.ext.pos w.ext.len
  let stride := p.v.format.dynamic.size
  let ⟨physical⟩ ← demand (dyn.file=⟨a,w.ext.len⟩ ∧ w.ext.len % stride=0) "linked and mapped DYNAMIC extents differ"
  have full := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero physical.2)
  have read : p.v.format.rows p.out dyn.file=.ok rows := by
    unfold View.activeRuntimeRows at seen
    dsimp only at seen
    rw [full,origin] at seen
    simpa only [physical.1,bind_pure] using seen

  let ⟨dk,pk,link,span⟩ := sections
  return ⟨dyn,pool,lookup ".dynamic" dyn d,lookup ".dynstr" pool k,⟨dk,pk,link⟩,read,span ▸ p.payload f⟩

def allNames (p : Model) (f : p.Frame) (w : Geometry p) (rows : Array (Nat × Nat))
    (seen : p.v.activeRuntimeRows p.out w.ext.pos w.ext.len (some w.pages)=.ok rows)
    (read : RefReader α) [BEq α] :
    Except String {value // p.v.stringRolesWith p.out read=.ok [value,value,value]} := do
  let n ← nominal p f w rows seen
  let ⟨a,pool⟩ ← p.poolForRows f w rows
  let ⟨r,ok⟩ ← getRead (read p.move.payload rows)
  have dyn : p.v.mappedDynamic p.out w.pages w.origin=.ok (w.ext.pos,rows) := by
    unfold View.mappedDynamic
    rw [w.declared]
    change (do return (w.ext.pos,← p.v.activeRuntimeRows p.out w.ext.pos w.ext.len (some w.pages)))=_
    rw [seen]; rfl
  return ⟨r,by simp [View.stringRolesWith,View.dynamicStringsWith,n.dynamic,n.strings,n.kinds.1,n.kinds.2.1,
    n.kinds.2.2,n.table,n.payload,w.mapped,w.selected,View.mappedRefsWith,View.mappedStringTable,
    dyn,pool,ok,List.mapM_cons,bind,Except.bind,pure,Except.pure]⟩
end CacheRetry
