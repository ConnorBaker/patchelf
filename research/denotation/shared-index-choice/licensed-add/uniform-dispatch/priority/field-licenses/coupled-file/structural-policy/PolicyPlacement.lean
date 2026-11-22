import RoleShape
import CoordFrame
open Patchelf Elf ClassView StoredNeeded EarlierRoot FixedOrigin.GrowingNames
namespace CoupledPolicy
attribute [local instance] ClassView.byteArrayLawfulBEq
structure ReadsAt (q : Offer src text) (rs : Rows) (bs : ByteArray) : Type where
  actual : Common q.vf q.vf.format (FixedOrigin.GrowingNames.actual q.vf q.vf.format (emit src q.ws)) q.uses rs bs

private abbrev proj (q : Offer src text) : SourceReads.File :=
  Staged.file src q.ws ⟨0,0⟩ {}
private theorem projActual (q : Offer src text) : proj q=SourceReads.actual (emit src q.ws) := by
  apply Staged.file_eq
  simp [Span.bytes]

def placement (q : Offer src text) (rs : Rows) (bs : ByteArray) :
    Except String (ReadsAt q rs bs) := do
  let v := q.vf
  let tab ← v.section src ".dynamic"
  let pool ← v.section src ".dynstr"
  let word := pool.file
  let area := tab.file
  let ext := Span.mk tab.addr area.len
  let ⟨live⟩ ← needProof (v.segments.any (·.kind == 2)=true) "missing DYNAMIC segment"
  let ⟨sect⟩ ← needProof (∀ x ∈ v.sections, x.kind=6 →
     TableSpan v.format x=area ∧ (v.sections[x.link]?).map (·.file)=some word) "distinct linked DYNAMIC or pool"
  let ⟨decoded⟩ ← needProof (StoredMeaning.Numeric src q.ws v.format area rs) "planned DYNAMIC first NULL or operand"
  let ⟨assigned⟩ ← needProof ((word,bs) ∈ q.ws ∧ Licensed src q.ws []) "missing complete planned pool assignment"
  let ⟨connect⟩ ← needProof (∀ w ∈ q.uses, ∀ a ∈ w.2,
    SourceReads.extents (proj q) v a.2=#[ext] ∧
    (v.runtimeOrigin (some a.1) src ext.pos (ext.len/v.format.dynamic.size*v.format.dynamic.size)).toOption=some area ∧
    (v.runtimeOrigin (some a.1) src pool.addr bs.size).toOption=some word) "a new program-table origin or LOAD elects other storage"
  let ⟨addr,ha⟩ ← PrefixAdd.marked (coord rs 5)
  let ⟨sz,hn⟩ ← PrefixAdd.marked (coord rs 10)
  let ⟨coords⟩ ← needProof (addr=pool.addr ∧ sz=bs.size) "planned pool address or counted size"
  have rows := StoredMeaning.numeric_rows decoded
  have wire := emit_word assigned.2 assigned.1
  have asOk {α : Type} {a : Except String α} {x : α} (h : a.toOption=some x) : a=.ok x := by
    cases a with | error => contradiction | ok => simpa [Except.toOption] using h
  return by
    refine ⟨⟨live,q.activated,?_,?_,?_,?_⟩⟩
    · intro s mem kind; change v.format.rows _ _=_
      rw [(sect s mem kind).1]; exact rows
    · intro s mem kind p look
      have eq := (sect s mem kind).2
      rw [look] at eq
      change some p.file=some word at eq
      change Except.ok _=_
      rw [Option.some.inj eq,wire]
    · intro w hw a ha'
      obtain ⟨ex,orig,_⟩ := connect w hw a ha'
      rw [projActual,SourceReads.extents_actual] at ex
      refine ⟨ext.pos,?_⟩
      change v.mappedDynamic _ _ _=_
      rw [View.mappedDynamic,ex]
      change (do return (ext.pos,← v.activeRuntimeRows (emit src q.ws) ext.pos ext.len (some a.1))) = _
      simp only [View.activeRuntimeRows,
        StoredMeaning.origin_same,asOk orig,rows,bind,Except.bind,pure,Except.pure]
    · intro w hw a ha'
      have orig := asOk (connect w hw a ha').2.2
      refine ⟨pool.addr,?_⟩
      change v.mappedPool _ _ _=_
      unfold coord at ha hn
      simp only [View.mappedPool,ha,hn,coords.1,coords.2,View.runtimeBytes,StoredMeaning.origin_same,
        orig,wire,bind,Except.bind,pure,Except.pure]

def shapeAt (q : Offer src text) {rs : Rows} {bs refs} (p : ReadsAt q rs bs)
    (names : pathRoleStrings bs rs=.ok refs)
    (read : pathNameSource (emit src q.ws)=.ok (some t)) :
    Except String (PLift (t.view=q.vf ∧ shape t=expected q.vf q.uses (rs,refs))) := do
  let ⟨fmt,id⟩ ← PrefixAdd.marked (identify ((proj q).window ⟨0,16⟩))
  let ⟨admit⟩ ← needProof (fmt=q.vf.format ∧ Staged.excluded (proj q) fmt=false) "source-assigned ELF encoding or eligibility"
  return ⟨by
    rw [projActual] at id admit
    have coreEq := actual_core id (show eligible fmt _=false from admit.2) q.interpreted
    rw [admit.1] at coreEq
    exact uniform p.actual names (coreEq.symm.trans read)⟩
end CoupledPolicy
