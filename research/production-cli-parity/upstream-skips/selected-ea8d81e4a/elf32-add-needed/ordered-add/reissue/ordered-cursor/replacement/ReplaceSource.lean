import WordResources
import ImportCommand

open Patchelf Elf CLI ClassView OrderedAdd StoredNeeded I386Image CompiledDependencies
namespace ReplaceSource
set_option maxHeartbeats 1600000
set_option smartUnfolding false
set_option linter.unusedSimpArgs false

structure Stored (src : ByteArray) (ps : List Names) where
  words : Words
  result : NeededReplacement.foreignStored src ps=.ok (emit src words)
  nominal : Effect src (emit src words) ps
  support : List Span
  combined : ∀ extra, Licensed src (extra++words) support → Effect src (emit src (extra++words)) ps

def stored (src : ByteArray) (ps : List Names) : Except String (Stored src ps) := do
  let ⟨(_,frame),cache⟩ ← getRead ((noRuntimeCache src.size).run src)
  let ⟨(((f,sites),aux),ss),original⟩ ← getRead ((requirements src.size).run src)
  let ⟨⟨xs,aligned⟩,words⟩ ← getRead (assign src ps f sites)
  let ws := writes sites xs
  let ⟨license⟩ ← demand (Licensed src ws (frame++ss)) "claimed provider index conflicts with a read"
  have witness : ∃ r, setFramed src ps frame=.ok r ∧ r.val=emit src ws := by
    unfold setFramed
    have mk {α : Type} {x : α} {a : Except String α} (h : a=.ok x) : marked a=.ok ⟨x,h⟩ := by cases h; rfl
    simp [mk original,words,ws,license,bind,Except.bind,pure,Except.pure]
  have hResult : NeededReplacement.foreignStored src ps=.ok (emit src ws) := by
    obtain ⟨r,hr,e⟩ := witness
    unfold NeededReplacement.foreignStored
    rw [cache]; dsimp only [bind,Except.bind]; rw [hr]; exact congrArg Except.ok e
  return ⟨ws,hResult,(by obtain ⟨r,_,e⟩ := witness; exact e ▸ r.property.1.2),ss,by
    intro extra lic
    have reconstructed := (requirements src.size).replay original (fun _ h => emit_read lic h)
    have actual := decoded (src := src) aligned (dst := emit src (extra++ws))
      (fun _ h => emit_word lic (List.mem_append_right extra h))
    exact ⟨xs.map Prod.fst,aux,by simp [interpret,original,actual.1,bind,Except.bind,pure,Except.pure],
      by simp [interpret,reconstructed,actual.2,bind,Except.bind,pure,Except.pure]⟩⟩

/-- Change a NEEDED index only to an already-referenced spelling in that particular role. -/
def sites (src : ByteArray) (f : Format) (table : Span) (rs : Array Row)
    (names : List (Nat × ByteArray)) (ps : List Names) : Except String (Array Row × Words) := do
  let mut next := #[]
  let mut words := []
  for ((tag,i),j) in rs.zipIdx do
    let mut k := i
    if tag==1 then
      let some n := names.lookup i | throw "missing source name"
      let new := rename ps n
      if new != n then
        let some dest := names.find? (fun e => e.2==new) | throw "replacement not among this role's source names"
        k := dest.1
        words := (← f.stringWord src (table.pos+j*f.dynamic.size) tag k)::words
    next := next.push (tag,k)
  return (next,words)

structure Layout (src : ByteArray) (old newName : ByteArray) where
  primary : Stored src [(old,newName)]
  extra : Words
  origin : Span
  before : List (List ByteArray)
  packets : ImportPlacement.Packet
  enrolled : dependencyCursor src=some origin
  read : dependencyReadings src origin=.ok before
  actual : dependencyReadings (emit src (extra++primary.words)) origin=.ok
    (before.map (DependencyEdit.request [] [] [(old,newName)]).apply)
  originalImports : i386Imports src=.ok packets
  finalImports : i386Imports (emit src (extra++primary.words))=.ok packets
  effect : Effect src (emit src (extra++primary.words)) [(old,newName)]

def prepare (src old newName : ByteArray) : Except String (Layout src old newName) := do
  let ps := [(old,newName)]
  let one ← stored src ps
  let ⟨q,enrolled⟩ ← takeOpt (dependencyCursor src) "unregistered cursor"
  let ⟨original,seen⟩ ← getRead (dependencyReadings src q)
  let v ← view src
  let ⟨ls,_⟩ ← takeOpt (v.i386Pages src) "missing i386 page roles"
  let d ← v.section src ".dynamic"
  let pool ← v.section src ".dynstr"
  let rows ← v.format.rows src d.file
  let fixed ← v.activeRuntimeRows src q.pos q.len (some ls)
  let anchor ← v.runtimeOrigin (some ls) src q.pos ((fixed.size+1)*v.format.dynamic.size)
  let (newRows,_) ← sites src v.format d.file rows (← mappedNames src ls rows) ps
  let (newFixed,extra) ← sites src v.format anchor fixed (← mappedNames src ls fixed) ps
  let all := extra++one.words
  let z ← projected src all pool v.format q newRows newFixed
  let ⟨ok⟩ ← demand (z.readings=original.map (DependencyEdit.request [] [] ps).apply) "original role indices disagree"
  let ⟨perm⟩ ← demand (Licensed src all [pool.file]) "changes string pool"
  let p := stable src all pool v.format
  have file : p.out=emit src all := stable_out perm
  let ⟨fr⟩ ← p.enroll
  let g ← p.geometry fr
  let ⟨a⟩ ← p.active fr g newRows
  let ⟨packet,oldImports,newImports⟩ ← ImportPlacement.fromOriginal src .empty (← (← ImportPlacement.original src).capture) p newRows fr g a
  let ⟨license⟩ ← demand (Licensed src all one.support) "conflicting assignments or changed provider metadata"
  return ⟨one,extra,q,original,packet,enrolled,seen,z.actual.trans (congrArg Except.ok ok),
    oldImports,file ▸ newImports,one.combined extra license⟩
end ReplaceSource
