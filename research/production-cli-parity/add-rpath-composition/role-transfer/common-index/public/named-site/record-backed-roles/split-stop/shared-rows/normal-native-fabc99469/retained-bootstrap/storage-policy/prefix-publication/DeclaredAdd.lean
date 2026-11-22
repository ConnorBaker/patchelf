import Anchored
import Patchelf.Elf.SourceInsertion.AppendNames
open Patchelf Elf ClassView StoredNeeded EarlierRoot
namespace PrefixAdd
abbrev marked (r : Except String α) : Except String {x // r=.ok x} := MonadAttach.attach (m := ExceptT String Id) r

def update (text : ByteArray) (refs : StringRefs) :=
  if refs.any (fun r => pathTag r.1) then refs.map fun r => if pathTag r.1 then (29,text) else r
  else refs.push (29,text)

theorem sectionRead (v : View) (i : v.sections[v.names]?=some names) (perm : Licensed src ws [names.file]) (key : String) :
    v.section (emit src ws) key=v.section src key := by
  simp only [View.section,i,emit_read perm List.mem_cons_self]

def physical (q : Offer src text) (va n : Nat) := q.vf.backingWith src.size
  (fun i => fieldAt src q.ws q.vf.format q.vf.format.program (q.vf.phBase i)) va n

theorem physical_ok (q : Offer src text) :
    physical q va n=q.vf.backing (emit src q.ws) va n := by
  simp only [physical,View.backing,field_fn,emit_size]

def direct (v : View) (bs : ByteArray) :=
  v.directStringRole bs "DYNAMIC runtime mapping differs from its file origin" "runtime string-table coordinate" "missing tag"

structure Pair (q : Offer src text) where
  table : ClassView.Section
  pool : ClassView.Section
  rows : Array (Nat × Nat)
  tableRead : q.vf.section (emit src q.ws) ".dynamic"=.ok table
  poolRead : q.vf.section (emit src q.ws) ".dynstr"=.ok pool
  kinds : table.kind=6 ∧ pool.kind=3 ∧ (q.vf.sections[table.link]? == some pool)=true
  decoded : q.vf.format.rows (emit src q.ws) table.file=.ok rows
  runtime : direct q.vf (emit src q.ws)=.ok ⟨table.file,rows,pool.file⟩
  wide : q.vf.format.wide=true

def roles (q : Offer src text) (p : Pair q) (spelling : refStrings (p.pool.file.bytes (emit src q.ws)) p.rows=.ok refs) :
    q.vf.stringRoles (emit src q.ws)=.ok [refs,refs] := by
  have ir : q.vf.i386Pages (emit src q.ws)=none := by simp [View.i386Pages,View.linuxI386,p.wide,guard,bind,Option.bind]
  have linked : q.vf.dynamicStrings (emit src q.ws)=.ok refs := by
    simp only [View.dynamicStrings,View.dynamicStringsWith,p.tableRead,p.poolRead,p.kinds.1,p.kinds.2.1,
      p.kinds.2.2,p.decoded,bind,Except.bind,pure,Except.pure]
    exact spelling
  unfold View.dynamicStrings at linked
  have m := p.runtime
  unfold direct at m
  simp only [View.stringRoles,View.stringRolesWith,linked,ir,runtimeStringsWith,m,spelling,
    bind,Except.bind,pure,Except.pure]

def pair (q : Offer src text) (rs : Array (Nat×Nat)) : Except String (Pair q) := do
  let v := q.vf
  let some ⟨names,ns⟩ := (v.sections[v.names]?).attach | throw "missing planned section names"
  let ⟨np⟩ ← needProof (Licensed src q.ws [names.file]) "changed section-designator bytes"
  let ⟨t,ht⟩ ← marked (v.section src ".dynamic")
  let ⟨s,hs⟩ ← marked (v.section src ".dynstr")
  let ⟨shape⟩ ← needProof (t.kind=6 ∧ s.kind=3 ∧ (v.sections[t.link]? == some s)=true) "independent section link"
  let ⟨num⟩ ← needProof (StoredMeaning.Numeric src q.ws v.format t.file rs) "declared numeric rows or first NULL disagree"
  let ⟨i,hp⟩ ← marked (uniqueIndex v.segments (·.kind==2) "runtime DYNAMIC")
  let f := fieldAt src q.ws v.format v.format.program (v.phBase i)
  let ⟨tab,tb⟩ ← marked (physical q (f .address) (f .fileSize))
  let coord := fun k => dynamicValue rs k "runtime string-table coordinate" "missing tag"
  let ⟨a,va⟩ ← marked (coord 5)
  let ⟨n,sz⟩ ← marked (coord 10)
  let ⟨pool,pl⟩ ← marked (physical q a n)
  let ⟨yes⟩ ← needProof (v.format.wide=true ∧ tab=t.file ∧ tab.pos=f .offset ∧ pool=s.file) "independent runtime backing"
  have table := (physical_ok q).symm.trans (tb.trans (congrArg Except.ok yes.2.1))
  have offset := yes.2.2.1
  have dst := (physical_ok q).symm.trans (pl.trans (congrArg Except.ok yes.2.2.2))
  have rows := StoredMeaning.numeric_rows num
  have eq : t.file.pos=f .offset := yes.2.1 ▸ offset
  return ⟨t,s,rs,(sectionRead v ns np _).trans ht,(sectionRead v ns np _).trans hs,shape,rows,by
    unfold direct View.directStringRole
    simp only [f,field_fn] at table eq
    dsimp only [v] at hp table eq rows dst
    simp only [hp,table,eq,beq_self_eq_true,need,ite_true,rows,bind,Except.bind,pure,Except.pure]
    unfold coord at va sz
    simp only [va,sz,dst],yes.1⟩
end PrefixAdd
