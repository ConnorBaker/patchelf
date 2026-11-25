import JointWords
import OneInput
import Editor.FirstRunpath
open Editor Header Dynamic FileReading CommandLaw
open private Image imageAt image Image.operandQuery Image.references Image.operands Image.pool
  Reference Reference.mk Operand.index readings withPath readPath from Editor.Dynamic
open private Command Word Word.text Word.bytes options fileEdit withHeader argument afterInterpreterPrint from Main

set_option maxHeartbeats 1500000
namespace JointFile
local instance : LawfulBEq Role where
  eq_of_beq := by intro a b h; cases a <;> cases b <;> simp_all [BEq.beq,instBEqRole.beq]
  rfl := by intro a; cases a <;> simp [BEq.beq,instBEqRole.beq]

/-- Read dynamic, symbol and version names through original byte windows and the proposed writes. -/
private def namesAt (v : View) : Except String Observations := do
  let g ← imageAt v
  let ops ← (Image.operandQuery g v.size).run.run v
  return readings (← ops.mapM fun op => do
    let n ← StringPool.lookup (Image.pool g) (Operand.index op)
    pure (Reference.mk op n))

private theorem names_source (b : ByteArray) : namesAt (.source b) = observe b := by
  simp [namesAt,observe,Image.references,Image.operands,View.source_size]

private def namedPath (b : ByteArray) (ws : Writes) (requested : ByteArray) :
    Option (PLift (printPath? (emit b ws) = .ok (some requested))) := do
  let q ← Fit.Named.project b ws
  let ⟨h⟩ ← verified ((readPath q.pool q.words).toOption = some requested)
  return ⟨q.read requested (okOfSome h) (fun _ _ p => pure p)⟩

def args (rev : Bool) (file path : String) :=
  (if rev then ["--no-default-lib","--set-rpath",path] else ["--set-rpath",path,"--no-default-lib"]) ++ [file]

private def command (file : String) (path : ByteArray) := fileCommand (some file) false none true (path := some path)

private theorem parsed (rev : Bool) (file path : String) (plain : file.startsWith "-" = false)
    (literal : path.startsWith "@" = false) : textOptions start (args rev file path) =
    pure (some (command file path.toUTF8)) := by
  cases rev <;> parseFileOptions plain [args,command,literal]

abbrev Plan := ByteArray × Writes × WordRow
def Plan.file (p : Plan) := emit p.1 p.2.1

private structure Row (src : ByteArray) (tag : Nat) (x : Nat ⊕ ByteArray) where
  plan : Plan
  before : Observations
  after : Observations
  input : observe src = .ok before
  output : observe plan.file = .ok after
  words : (prefixWords plan.file).map (List.filter (fun r => r.1 == tag)) = .ok [plan.2.2]
  verified : FirstRunpath.validate src tag x plan = .ok plan.file
  geometry : FirstRunpath.layout src tag x = .ok plan

private def checkRow (src : ByteArray) (tag : Nat) (x : Nat ⊕ ByteArray) : Option (Row src tag x) := do
  let ⟨(base,ws,row),geometry⟩ ← Wheel.acquire (FirstRunpath.layout src tag x)
  let view := View.schedule base ws
  let ⟨before,input⟩ ← Wheel.acquire (observe src)
  let ⟨after,hn⟩ ← Wheel.acquire (namesAt view)
  let ⟨rs,hw⟩ ← Wheel.acquire (wordsAt view)
  have output : observe (emit base ws) = .ok after := by simpa only [view,View.schedule_eq,names_source] using hn
  have words : prefixWords (emit base ws) = .ok rs := by simpa only [view,View.schedule_eq,words_source] using hw
  let ⟨retains,active⟩ ← FileReading.verified (after.filter (·.1 != .dynamic tag) = before ∧ rs.filter (·.1 == tag) = [row])
  let checked (valid : FirstRunpath.validate src tag x (base,ws,row) = .ok (emit base ws)) :
      Row src tag x := ⟨(base,ws,row),before,after,input,output,by simp [Plan.file,words,Except.map,active],valid,geometry⟩
  match hx : x with
  | .inl n =>
    return checked (by simp [FirstRunpath.validate,hx,input,output,words,retains,active,bind,Except.bind,pure,Except.pure])
  | .inr name =>
    let ⟨nameSeen⟩ ← FileReading.verified (after.filter (·.1 == .dynamic tag) = [(.dynamic tag,name)])
    let ⟨printed⟩ ← namedPath base ws name
    return checked (by simp [FirstRunpath.validate,hx,input,output,words,retains,active,nameSeen,printed,bind,Except.bind,pure,Except.pure])

private theorem Row.winner (q : Row src tag x) {previous : Except String ByteArray}
    (miss : previous = .error reason) :
    FirstRunpath.insert previous src tag x false none = .ok q.plan.file := by
  simp [FirstRunpath.insert,FirstRunpath.realize,miss,q.geometry,q.verified,bind,Except.bind]
  rfl

structure Publication (src : ByteArray) (file path : String) where
  pathPlan : Plan
  flagPlan : Plan
  before : Observations
  after : Observations
  firstEdit : FirstRunpath.insert (insertName src 29 path.toUTF8 none) src 29 (.inr path.toUTF8) false none = .ok pathPlan.file
  secondEdit : FirstRunpath.insert (noDefaultLib pathPlan.file) pathPlan.file flags1 (.inl nodeflib) false none = .ok flagPlan.file
  requested : after.filter (·.1 == .dynamic 29) = [(.dynamic 29,path.toUTF8)]
  oldNames : observe src = .ok before
  newNames : observe flagPlan.file = .ok after
  retained : after.filter (·.1 != .dynamic 29) = before
  named : printPath? flagPlan.file = .ok (some path.toUTF8)
  flags : (prefixWords flagPlan.file).map (List.filter (fun r => r.1 == flags1)) = .ok [(flags1,nodeflib)]
  debugger : Nat
  oldDebugger : debuggerSlot (.source src) = some debugger
  newDebugger : debuggerSlot (.source flagPlan.file) = some debugger
  fileAction : ∀ rev w env wr, file.startsWith "-" = false → path.startsWith "@" = false →
    (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env → SearchPath.readFile file env = .ok src wr →
    mainBytes ((args rev file path).map String.toUTF8) w = writeResult file flagPlan.file wr

private def refused (x : Except String α) : Option {reason // x = .error reason} :=
  match x with | .error reason => some ⟨reason,rfl⟩ | .ok _ => none

def qualify (src : ByteArray) (file path : String) : Option (Publication src file path) := do
  let name := path.toUTF8
  let ⟨head,cache,nonempty⟩ ← FileReading.verified ((Header.check src).toOption = some () ∧ cacheMarker src = false ∧ name.isEmpty = false)
  let header := okOfSome head
  let ⟨some ns,roots⟩ ← Wheel.acquire (pathNames? src true) | none
  let ⟨noR,noP,absR,absP⟩ ← FileReading.verified
    (ns.lookup 15 = none ∧ ns.lookup 29 = none ∧ ns.filterMap (fun r => if r.1 == 15 then some r.2 else none) = [] ∧ ns.filterMap (fun r => if r.1 == 29 then some r.2 else none) = [])
  let ⟨original,hs⟩ ← Wheel.acquire (prefixWords src)
  let ⟨absF⟩ ← FileReading.verified (original.filter (·.1 == flags1) = [])
  let first ← checkRow src 29 (.inr name)
  let mid := first.plan.file
  let second ← checkRow mid flags1 (.inl nodeflib)
  let out := second.plan.file
  let ⟨tag,unchanged,requested⟩ ← FileReading.verified (second.plan.2.2 = (flags1,nodeflib) ∧
    second.after.filter (·.1 != .dynamic 29) = first.before ∧ second.after.filter (·.1 == .dynamic 29) = [(.dynamic 29,name)])
  let ⟨shown⟩ ← namedPath second.plan.1 second.plan.2.1 name
  let ⟨debug,oldDebug⟩ ← (debuggerSlot (.source src)).attach
  let ⟨same⟩ ← FileReading.verified (debuggerSlot (View.schedule second.plan.1 second.plan.2.1) = some debug)
  have newDebug : debuggerSlot (.source out) = some debug := by simpa only [out,Plan.file,View.schedule_eq] using same
  have flags := second.words.trans (congrArg (fun r => (Except.ok [r] : Except String _)) tag)
  have diff : out ≠ src := by
    intro same
    change (prefixWords out).map _ = _ at flags
    rw [same,hs] at flags
    simp [Except.map,absF] at flags
  let ⟨_,h₁⟩ ← refused (insertName src 29 name none)
  let ⟨_,h₂⟩ ← refused (noDefaultLib mid false none)
  have pathEdit := first.winner h₁
  have flagEdit : FirstRunpath.insert (noDefaultLib first.plan.file) first.plan.file 1879048187 (.inl 2048) false none = .ok out := second.winner h₂
  have pathShown : printPath? out = .ok (some name) := shown
  have action : fileEdit src (command file name) = pure (some out) := by
    simp only [beq_iff_eq] at absR absP
    simp [fileEdit,withHeader,afterInterpreterPrint,command,fileCommand,header,roots,noR,noP,absR,absP,
      cache,nonempty,ResolutionCache.edit,IO.ofExcept,pathEdit,flagEdit,pathShown,diff,
      show ByteArray.empty.isEmpty = true from rfl]
  return ⟨first.plan,second.plan,first.before,second.after,pathEdit,flagEdit,requested,first.input,second.output,unchanged,shown,flags,debug,oldDebug,newDebug,by
    intro rev w env wr plain literal quiet read
    rw [singleQuiet _ (by cases rev <;> rfl) file _ (parsed rev file path plain literal) rfl rfl rfl quiet read]
    exact publishWrite _ (by rw [action]; rfl)⟩

end JointFile
