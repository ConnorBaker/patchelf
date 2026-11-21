import ProviderReads
import SlotWords
import NoteByUse
import OriginalGuards
import CursorRoles
open Patchelf Elf CLI ClassView StoredNeeded OrderedAdd NeededReplacement MappedRequirements I386Image
open ClassView.NeededRoleRows
namespace CursorProvider
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
private theorem map_eq {a b : α → Except String β} (xs : List α) (h : ∀ s ∈ xs, a s=b s) : xs.mapM a=xs.mapM b := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons,h x (by simp),ih (fun s hs => h s (by simp [hs]))]
def nominal (src : ByteArray) (ws : Words) (ps : List Names) : Except String (PLift (Effect src (emit src ws) ps)) := do
  let ⟨(((f,rows),aux),ss),shape⟩ ← record ((requirements src.size).run src)
  let ⟨lic⟩ ← needProof (Licensed src ws ss) "nominal footprint changed"
  let ⟨vals,old⟩ ← record (rows.mapM fun r => decode f r (r.word.bytes src))
  let ⟨fresh,actual⟩ ← record (rows.mapM fun r => decode f r (poolCells src ws r.word))
  let ⟨goal⟩ ← needProof (fresh=vals.map (action ps) ∧ ∀ r ∈ rows, r.word.pos+r.word.len≤src.size) "nominal action differs"
  have sh := (requirements src.size).replay shape (fun _ h => emit_read lic h)
  have words : rows.mapM (fun r => decode f r (r.word.bytes (emit src ws)))=Except.ok fresh := by
    rw [←actual]; apply map_eq
    intro r hr
    rw [poolCells_emitted ⟨lic.1,by simp⟩ (goal.2 r hr)]
  return ⟨⟨vals,aux,by simp [interpret,shape,old,bind,Except.bind,pure,Except.pure],
    by simp [interpret,emit_size,sh,words,goal.1,bind,Except.bind,pure,Except.pure]⟩⟩

def bare (old name : ByteArray) (dest : String) : FlagArgs :=
  {values := [("--output",.inl dest)],replacements := [(old,name)],files := #["input.elf"]}

structure EffectAt (src out old name : ByteArray) (q : Span) where
  before : List (List ByteArray)
  source : dependencyReadings src q=.ok before
  fresh : dependencyReadings out q=.ok (before.map (DependencyEdit.request [] [] [(old,name)]).apply)
  cache : ∃ ss,(noRuntimeCache src.size).run src=.ok ((),ss) ∧ (noRuntimeCache out.size).run out=.ok ((),ss)
  providers : ∃ s t, elect src=.ok (some s) ∧ elect out=.ok (some t) ∧
    (rolesMeaning s.view.format s.roles [(old,name)] == rolesMeaning t.view.format t.roles [])=true
  declared : Effect src out [(old,name)]
  normal : ∀ dest,checkDependencyRequest src out q (bare old name dest) (.request [] [] [(old,name)])=.ok ()

def assess (src old name : ByteArray) (q : Span) (ws : Words) : Except String (EffectAt src (emit src ws) old name q) := do
  let pairs := [(old,name)]
  let out := emit src ws
  let ⟨before,seen⟩ ← record (dependencyReadings src q)
  let v ← view src
  let some ls := v.i386Pages src | throw "no source pages"
  let dyn ← v.section src ".dynamic"
  let pool ← v.section src ".dynstr"
  let orig ← v.format.rows src dyn.file
  let fixed ← v.activeRuntimeRows src q.pos q.len (some ls)
  let atFixed ← v.runtimeOrigin (some ls) src q.pos ((fixed.size+1)*v.format.dynamic.size)
  let rows := NeededRoleRows.projected v.format dyn.file orig.size src ws
  let fx := NeededRoleRows.projected v.format atFixed fixed.size src ws
  let z ← CompiledDependencies.projected src ws pool v.format q rows fx
  let ⟨ok⟩ ← needProof (z.readings=before.map (DependencyEdit.request [] [] pairs).apply) "dependency action differs"
  let reads := z.actual.trans (congrArg Except.ok ok)
  let ⟨g,_⟩ ← DependencyGuard.originalWords src ws pool v.format rows
  let ⟨v0,parsed⟩ ← record (view src)
  let ⟨n0,names⟩ ← record (v0.stringRoles src pathStringTag)
  let wanted := n0.map fun rs => addedDynamicStrings [] <| (keptDynamicStrings [] false rs).map fun (tag,n) =>
    (tag,if tag==1 then rename pairs n else n)
  let ⟨action⟩ ← needProof ((g.refs==wanted)=true) "dynamic string action differs"
  let ⟨(s,t),s0,s1,roles⟩ ← ReadProjection.elected src ws pairs
  let ⟨eff⟩ ← nominal src ws pairs
  let ⟨((),ss),sourceCache⟩ ← record ((noRuntimeCache src.size).run src)
  let ⟨keep⟩ ← needProof (Licensed src ws ss) "cache reading changes"
  have after := (noRuntimeCache src.size).replay sourceCache (fun _ h => emit_read keep h)
  have payload : keepDependencyPayloads src out=.ok () := by
    obtain ⟨packet,first,last,self⟩ := g.imports
    obtain ⟨objects,a,b⟩ := g.objects
    simp [out,keepDependencyPayloads,g.reloc,first,checkI386Imports,last,self,a,b,need,bind,Except.bind,pure,Except.pure]
  let ⟨ns,oldNote,newNote⟩ ← NoteSelectors.checked src ws
  let ⟨linux⟩ ← needProof (v0.linuxI386 src=true) "not a Linux i386 package"
  have ops : retainForeignOperands src out=.ok () := by
    by_cases eq : (src==out)=true
    · simp [retainForeignOperands,eq,pure,Except.pure]
    · simp [retainForeignOperands,eq,parsed,linux,g.reloc,oldNote,newNote,out,bind,Except.bind,pure,Except.pure] at *
  have namesEq := eq_of_beq action
  return ⟨before,seen,reads,⟨ss,sourceCache,by simpa [emit_size] using after⟩,⟨s,t,s0,s1,roles⟩,eff,by
    intro dest
    rcases eff with ⟨values,aux,si,ti⟩
    unfold checkDependencyRequest
    simp [bare,out,seen,reads,payload,parsed,names,g.parse,g.namesRead,namesEq,wanted,s0,s1,roles,si,ti,
      pairs,FlagArgs.byteStrings,FlagArgs.bytesValue,need,checkI386Imports,ops,bind,Except.bind,pure,Except.pure]⟩
end CursorProvider
