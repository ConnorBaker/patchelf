import AssignmentChoice
import WheelStage
import Named
import VersionFields
open Editor Header Dynamic FileReading CommandLaw
open private Image Image.strtab Image.ss Image.metadata Image.references Image.editReads Image.ps
  image keepDynamicObjects windows require hasProgram retainIndices place readings expected held readPath observedAt from Editor.Dynamic
open private parsed from Public
open private fileEdit from Main

namespace PublishedSet
private def named (src : ByteArray) (ws : Writes) (path : ByteArray) :
    Option (PLift (printPath? (emit src ws) = .ok (some path))) := do
  let n ← Fit.Named.project src ws
  let ⟨seen⟩ ← verified ((readPath n.pool n.words).toOption = some path)
  return ⟨n.read path (okOfSome seen) (fun _ _ p => pure p)⟩

def Framed (mid out : ByteArray) (areas : List Area) : Prop :=
  mid.size ≤ out.size ∧ ∀ a ∈ areas, a.stop ≤ mid.size → a.bytes out = a.bytes mid

private def other (mid : ByteArray) (possible : Option Writes)
    (areas : List Area) (path : ByteArray) :
    Option (PLift (∀ x, possible = some x →
      Framed mid (emit mid x) areas ∧ printPath? (emit mid x) = .ok (some path))) := do
  match hp : possible with
  | none => return ⟨by simp [hp]⟩
  | some x =>
    let ⟨frame⟩ ← verified (preserves mid areas x = true)
    let ⟨seen⟩ ← named mid x path
    return ⟨by
      rintro _ h
      rw [hp] at h
      cases h
      exact ⟨⟨Fit.emit_grows ..,fun a ha b => OldStorage.emit_keeps _ _ _ _ frame ha b⟩,seen⟩⟩

private def entries (ns : Names) (tag : Nat) := ns.filterMap fun r => if r.1 = tag then some r.2 else none
private abbrev count (ns : Names) (tag : Nat) := (entries ns tag).length

private theorem publish {src out : ByteArray} {text : String} {ns : Names} {old : ByteArray}
    (literal : text.startsWith "@" = false) (head : Header.check src = .ok ())
    (names : pathNames? src true = .ok (some ns)) (path : ((ns.lookup 29).or (ns.lookup 15)) = some old)
    (one : ¬ 1 < count ns 15 + count ns 29) (trigger : (old != text.toUTF8 || false != !(entries ns 15).isEmpty) = true) (unmarked : cacheMarker src = false)
    (editOk : edit src (setSearchPath false text.toUTF8) = .ok out)
    (printed : printPath? out = .ok (some text.toUTF8)) (changed : out ≠ src) :
    ∀ (name : String) w env wr, name.startsWith "-" = false →
      (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env → Editor.SearchPath.readFile name env = .ok src wr →
      mainBytes ((Fit.argv false name text).map String.toUTF8) w = writeResult name out wr := by
  intro file w env wr plain quiet read
  have set : edit src (setSearchPath false text.toByteArray) = .ok out := editOk
  unfold count entries at one
  have go : (! (old == text.toByteArray) ||
      ! (false == !(ns.filterMap fun r => if r.1 == 15 then some r.2 else none).isEmpty)) = true := by
    change (old != text.toByteArray || false != !(entries ns 15).isEmpty) = true at trigger
    simpa only [entries,beq_iff_eq,bne] using trigger
  have action : fileEdit src (fileCommand (some file) false none false {} false false none (some text.toByteArray)) = pure (some out) := by
    simp [fileEdit,fileCommand,printed,head,names,path,one,unmarked,changed,ResolutionCache.edit,set,
      IO.ofExcept,bne,show ByteArray.empty.isEmpty = true from rfl]
    exact ite_eq_left go
  rw [mainBytes_text,singleCommand _ rfl file false false none {} false none (some text.toByteArray)
    (parsed false file text plain literal)]
  exact (atRead _ (readFileMode_quiet quiet read)).trans (publishWrite _ (by rw [action]; rfl))

private def rights (a : NameAssignment src req false) (f : Image) : List Area :=
  a.support.2 ++ Image.metadata f ++ (Image.ss f).toList.filterMap fun s => if s.kind == 8 then none else some s.file

structure Publication (src : ByteArray) (text : String) where
  firstWrites : Writes
  areas : List Area
  source : ∃ (a : NameAssignment src (setSearchPath false text.toUTF8) false), ∃ ix move fresh,
    nameAssignment src (setSearchPath false text.toUTF8) false = .ok a ∧
    retainIndices src a.pool a.support.2 a.rs (setSearchPath false text.toUTF8) false a.tags = .ok ix ∧
    place a.v src a.pool none (some a.support) false = .ok move ∧
    firstWrites = ix ++ a.clean.map (fun (i,b) => ((Image.strtab a.v).file.pos+i,b)) ++ move ∧
    image (emit src firstWrites) = .ok fresh ∧ areas = rights a fresh
  firstStored : StoredPaths src (emit src firstWrites) (setSearchPath false text.toUTF8)
  published : ∃ out, edit src (setSearchPath false text.toUTF8) = .ok out ∧
    Realizes src out (setSearchPath false text.toUTF8) ∧ PathEffect src out (setSearchPath false text.toUTF8) false ∧
    Framed (emit src firstWrites) out areas ∧ printPath? out = .ok (some text.toUTF8) ∧ out ≠ src ∧
    ∀ (file : String) w env wr, file.startsWith "-" = false →
      (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env → Editor.SearchPath.readFile file env = .ok src wr →
      mainBytes ((Fit.argv false file text).map String.toUTF8) w = writeResult file out wr

def fromSource (src : ByteArray) (text : String) : Option (Publication src text) := do
  let req := setSearchPath false text.toUTF8
  let ⟨(),head⟩ ← Wheel.acquire (Header.check src)
  let ⟨some ns,names⟩ ← Wheel.acquire (pathNames? src true) | none
  let ⟨old,path⟩ ← ((ns.lookup 29).or (ns.lookup 15)).attach
  let ⟨literal,one,trigger,uncached⟩ ← verified (text.startsWith "@" = false ∧
    (¬ 1 < count ns 15 + count ns 29) ∧ (old != text.toUTF8 || false != !(entries ns 15).isEmpty) = true ∧ cacheMarker src = false)
  let ⟨a,picked⟩ ← Wheel.acquire (nameAssignment src req false)
  let ⟨ix,indices⟩ ← Wheel.acquire (retainIndices src a.pool a.support.2 a.rs req false a.tags)
  let ⟨move,placed⟩ ← Wheel.acquire (place a.v src a.pool none (some a.support) false)
  let ws := ix ++ a.clean.map (fun (i,b) => ((Image.strtab a.v).file.pos+i,b)) ++ move
  let mid := emit src ws
  let ⟨f,geom⟩ ← Wheel.predicted src ws
  let ⟨(),objects⟩ ← Wheel.acquire (keepDynamicObjects a.v f src mid)
  let ⟨rs,refs⟩ ← Wheel.acquire (Image.references f mid)
  let win := windows a.v f mid a.clean
  let ⟨wanted,distinct,stored⟩ ← verified (readings rs = (readings a.rs).map req ∧ (readings a.rs).map req ≠ readings a.rs ∧ win.all (fun w => decide (w.2.1 = w.1 ∧ w.2.2 = w.1)) = true)
  let areas := rights a f
  let ⟨first⟩ ← named src ws text.toUTF8
  let ⟨later⟩ ← other mid (Fit.Choice.alternate a move f mid) areas text.toUTF8
  return ⟨ws,areas,⟨a,ix,move,f,picked,indices,placed,rfl,geom,rfl⟩,⟨win,by change pathWindows src (emit src ws) req false = .ok win; simp only [pathWindows,a.input,a.references,a.reads,geom,a.retired,bind,Except.bind,pure,Except.pure]; rfl,
    fun w hw => of_decide_eq_true (List.all_eq_true.mp stored w hw)⟩,by
    obtain ⟨out,actual,branch⟩ := Fit.Choice.chosen a uncached indices placed rfl geom objects refs wanted stored picked
    have kept : Framed mid out areas ∧ printPath? out = .ok (some text.toUTF8) := by
      rcases branch with rfl | ⟨x,h,rfl⟩
      · exact ⟨⟨Nat.le_refl _,fun _ _ _ => rfl⟩,first⟩
      · exact later x h
    have changed : out ≠ src := by
      obtain ⟨old,was,now⟩ := (edit_reads actual).1
      obtain rfl := Except.ok.inj (was.symm.trans (observedAt a.input a.references))
      rintro rfl
      exact distinct (Except.ok.inj (now.symm.trans was))
    exact ⟨out,actual,(edit_reads actual).1,(edit_reads actual).2,kept.1,kept.2,changed,
      publish literal head names path one trigger uncached actual kept.2 changed⟩⟩
/-- Original reader rights can be discharged before the first write. -/
theorem Publication.retained (p : Publication src text) :
    ∃ out, edit src (setSearchPath false text.toUTF8) = .ok out ∧
      ∀ a ∈ p.areas, a.stop ≤ src.size → preserves src [a] p.firstWrites = true → a.bytes out = a.bytes src := by
  obtain ⟨out,done,_,_,framed,_⟩ := p.published
  refine ⟨out,done,fun a member bound held => ?_⟩
  exact (framed.2 a member (Nat.le_trans bound (Fit.emit_grows ..))).trans
    (OldStorage.emit_keeps _ _ [a] a held (by simp) bound)
end PublishedSet
#print axioms PublishedSet.fromSource
