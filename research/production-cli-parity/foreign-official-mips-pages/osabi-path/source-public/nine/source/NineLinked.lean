import NineMode
open Patchelf Elf ClassView StoredNeeded ModeVersions
namespace ModeNine

def linkedNames (v : View) (bs : ByteArray) (req : Option (Nat×ByteArray)) := do
  let dyn ← v.section bs ".dynamic"
  let pool ← v.section bs ".dynstr"
  names req (pool.file.bytes bs) (← v.format.rows bs dyn.file)

def linkedPair (s : ModeWitness.Scene src text t) (mode : t=15 ∨ t=29) :
    Except String {z // linkedNames s.v src (some (t,text))=.ok z ∧
      linkedNames s.v (emit src s.ws) none=.ok z} := do
  let ⟨name,hn⟩ ← readOriginal ((s.v.sections[s.v.names]?).elim (.error "missing section names") Except.ok)
  have atNames : s.v.sections[s.v.names]?=some name := by cases h : s.v.sections[s.v.names]? <;> simp_all
  let ⟨sname⟩ ← keep src s.ws name.file
  have named (n : String) : s.v.section (emit src s.ws) n=s.v.section src n := by simp only [View.section,atNames,sname]
  let ⟨dyn,hd⟩ ← readOriginal (s.v.section src ".dynamic")
  let ⟨pool,hp⟩ ← readOriginal (s.v.section src ".dynstr")
  let ⟨bytes⟩ ← keep src s.ws pool.file
  let ⟨old,hr⟩ ← readOriginal (s.v.format.rows src dyn.file)
  let some i := s.roles.findFinIdx? (fun r => r.table==dyn.file && r.rows==old) | throw "no linked table"
  let ⟨atTable⟩ ← needProof (s.roles[i].table=dyn.file ∧ s.roles[i].rows=old) "different linked table"
  have ht : s.v.format.rows (emit src s.ws) dyn.file=Except.ok (old.map (ModeSource.tagOnly t)) := by
    simpa only [←atTable.1,←atTable.2] using s.rows i
  let ⟨n,first,last⟩ ← namesPair text (pool.file.bytes src) old mode
  return ⟨n,by simpa [linkedNames,hd,hp,hr,bind,Except.bind] using first,
    by simpa [linkedNames,named,hd,hp,ht,bytes,bind,Except.bind] using last⟩
end ModeNine
