import ModeResidual
open Patchelf Elf ClassView StoredNeeded
namespace ModeVersions
/-- Reopen the actual linked getter from an originally elected table and pool. -/
def linkedNames (s : ModeWitness.Source src text tag) (mode : tag=15 ∨ tag=29) :
    Except String {refs // s.v.dynamicStrings src=.ok refs ∧
      s.v.dynamicStrings (emit src s.ws)=.ok (setPathRefs tag none refs)} := do
  let ⟨names,hn⟩ ← readOriginal ((s.v.sections[s.v.names]?).elim (.error "missing section names") Except.ok)
  have namesAt : s.v.sections[s.v.names]?=some names := by cases h : s.v.sections[s.v.names]? <;> simp_all
  let ⟨strings⟩ ← keep src s.ws names.file
  have named (n : String) : s.v.section (emit src s.ws) n=s.v.section src n := by
    simp only [View.section,namesAt,strings]
  let ⟨dyn,hd⟩ ← readOriginal (s.v.section src ".dynamic")
  let ⟨pool,hp⟩ ← readOriginal (s.v.section src ".dynstr")
  let ⟨kind⟩ ← needProof (dyn.kind=6 ∧ (dyn.kind==6 && pool.kind==3 && s.v.sections[dyn.link]?==some pool)=true)
    "inconsistent original linked strings"
  let ⟨bytes⟩ ← keep src s.ws pool.file
  let ⟨active,hr⟩ ← readOriginal (s.v.format.rows src dyn.file)
  let some i := s.roles.findFinIdx? (fun r => r.table==dyn.file && r.pool==pool.file && r.rows==active)
    | throw "linked source table was not elected"
  let r := s.roles[i]
  let ⟨where_⟩ ← needProof (r.table=dyn.file ∧ r.pool=pool.file ∧ r.rows=active) "different original linked table"
  let ⟨refs,read⟩ ← readOriginal (refStrings (pool.file.bytes src) active)
  have fresh : s.v.format.rows (emit src s.ws) dyn.file=.ok (active.map (ModeSource.tagOnly tag)) := by
    simpa only [←where_.1,←where_.2.2] using s.rows i
  have mapped : refs.map (ModeSource.tagOnly tag)=setPathRefs tag none refs := by
    apply Array.map_congr_left
    rintro ⟨k,n⟩ _
    rfl
  have valid : pool.kind=3 ∧ (s.v.sections[dyn.link]?==some pool)=true := by
    simpa only [kind.1,beq_self_eq_true,Bool.true_and,Bool.and_eq_true,beq_iff_eq] using kind.2
  return ⟨refs,by
    simp [View.dynamicStrings,hd,hp,kind.1,valid.1,valid.2,hr,read,bind,Except.bind,pure,Except.pure],by
    simp only [View.dynamicStrings,named,hd,hp,kind.1,valid.1,valid.2,
      show (6==8)=false from rfl,show (6==6)=true from rfl,show (3==3)=true from rfl,
      Bool.false_eq_true,if_false,Bool.true_and,if_true,bind,Except.bind,pure,Except.pure,bytes,fresh]
    rw [ModeSource.tag_refs _ _ mode,read]
    exact congrArg Except.ok mapped⟩
end ModeVersions
