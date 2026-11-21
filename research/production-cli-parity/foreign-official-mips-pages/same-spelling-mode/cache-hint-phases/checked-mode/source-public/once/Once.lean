import CacheStage
open Patchelf.Elf ClassView Patchelf.CLI
namespace CacheMode.Once
set_option linter.unusedSimpArgs false
attribute [local irreducible] view mipsPathMode insertPath replaceSlot insertDynamicString
  mipsPathSource mipsPathObjects mipsPathVersions retainMipsRoles retainRuntimeRelocations
  retainedPathStorage StoredRunpath.setWithCapacity StoredRunpath.samePath View.dynamicStrings linuxMips32


def runAt (v : View) (attempt : Unit → Except String ByteArray) (input : ByteArray) (text : ByteArray) (force : Bool)
    (interp : Option ByteArray) (page : Nat) (keepOld : Bool) : Except String ByteArray := do
  if !force && interp.isNone then
    if let .ok target := StoredRunpath.setWithCapacity v input text then return target
    if StoredRunpath.samePath input text then return input
  let refs ← v.dynamicStrings input
  if refs.any (fun (t,_) => t == 15 || t == 29) then
    let source ← match interp with
      | some ip => if ip.isEmpty then pure input else v.setInterpreter input ip
      | none => pure input
    let tag := if force then 15 else 29
    if linuxMips32 input && interp.isNone && refs.any (fun (k,n) => pathTag k && n == text) then
      if let .ok out := attempt () then return out
    match replaceSlot source text force page (versionedMips := interp.isNone && !keepOld) with
    | .ok out => return out
    | .error why =>
      let previous := do
        unless appendedPath refs tag text do throw why
        let out ← insertDynamicString source text tag false none page keepOld true
        retainedPathStorage (← view source) (← view out) source out
        return out
      match previous with
      | .ok out => return out
      | .error previousError =>
        unless linuxMips32 source && interp.isNone && !keepOld && !text.isEmpty do throw previousError
        let versions ← mipsPathVersions source
        let cleaned ← mipsPathSource (← view source) source false
        let out ← insertDynamicString cleaned text tag false none page false true (mipsPath := true)
        retainMipsRoles source out (some (setPathRefs tag (some (InterpSection.visible text))))
        need ((← mipsPathObjects source) == (← mipsPathObjects out)) "MIPS initial object value changed"
        need (versions == (← mipsPathVersions out)) "MIPS version or symbol meaning changed"
        retainRuntimeRelocations source out
        return out
  else insertPath input text force interp page keepOld


/-- Same public class dispatcher on every result, including errors and early returns. -/
theorem run_eq (src text : ByteArray) (f : Bool) (ip : Option ByteArray) (pg : Nat) (keep : Bool) :
    setClassPath src text f ip pg keep =
    (do let v ← view src
        runAt v (fun _ => mipsPathMode v src text (if f then 15 else 29)) src text f ip pg keep) := by
  unfold runAt setClassPath
  rfl

@[simp] theorem forget (x : Except String α) : (modeRead x).map Subtype.val=x := by cases x <;> rfl

theorem seen_ok {x : Except String α} (h : x=.ok a) : modeRead x=.ok ⟨a,h⟩ := by cases h; rfl
theorem seen_bad {x : Except String α} (h : x=.error e) : modeRead x=.error e := by cases h; rfl

def fallback (a : FlagArgs) (opts : Options) (src out text : ByteArray) (v : View) (hv : view src=.ok v)
    (ticket : Thunk (Except String {b // mipsPathMode v src text (if opts.forceRpath then 15 else 29)=.ok b})) :
    Except String {b : ByteArray // ∃ v, ClassView.view src = .ok v ∧
      ClassView.mipsPathMode v src text (if opts.forceRpath then 15 else 29) = .ok b} := do
  let tag := if opts.forceRpath then 15 else 29
  ClassView.need (a.ordinaryPathSet && ClassView.linuxMips32 src && text == "$ORIGIN/libs".toUTF8 &&
    src[18]? != some 62) "outside singleton MIPS SET profile"
  let ⟨b,written⟩ ← ticket.get
  ClassView.need (b == out) "candidate differs from checked MIPS retag"
  mipsModePublication src out text tag
  let sec ← v.section src ".note.nixos.ldcache"
  let old ← ClassView.roleNotes src
  faithfulHints v src text sec old
  let fresh ← ClassView.view out
  ClassView.need ((← ClassView.roleNotes out) == old &&
    (← fresh.section out ".note.nixos.ldcache").file.bytes out == sec.file.bytes src)
    "cache record changed"
  return ⟨b,v,hv,written⟩

def shared (v : View) (src text : ByteArray) (force : Bool) :=
  Thunk.mk fun _ => modeRead (mipsPathMode v src text (if force then 15 else 29))

theorem fallback_eq (a opts src out text) (v : View) (hv : view src=.ok v) :
    fallback a opts src out text v hv (shared v src text opts.forceRpath) =
      faithfulMode a opts src out text := by
  unfold faithfulMode fallback
  simp only [seen_ok hv,shared,Thunk.get,bind,Except.bind]

def late (a : FlagArgs) (opts : Options) (src text : ByteArray) (pg : Nat) (keep : Bool)
    (alternative : Unit → Except String ByteArray := fun _ => .error "") : Except String ByteArray := do
  let out ← setClassPath src text opts.forceRpath none pg keep
  match cachePublication src out alternative with
  | .ok chosen => return chosen
  | .error why => ((faithfulMode a opts src out text).map Subtype.val).mapError (fun _ => why)

def once (a : FlagArgs) (opts : Options) (src text : ByteArray) (pg : Nat) (keep : Bool)
    (alternative : Unit → Except String ByteArray := fun _ => .error "") : Except String ByteArray := do
  let ⟨v,hv⟩ ← modeRead (view src)
  let ticket := shared v src text opts.forceRpath
  let out ← runAt v (fun _ => ticket.get.map Subtype.val) src text opts.forceRpath none pg keep
  match cachePublication src out alternative with
  | .ok chosen => return chosen
  | .error why => ((fallback a opts src out text v hv ticket).map Subtype.val).mapError (fun _ => why)

theorem same (a opts src text pg keep) (alternative : Unit → Except String ByteArray := fun _ => .error "") :
    once a opts src text pg keep alternative=late a opts src text pg keep alternative := by
  cases h : view src with
  | error why =>
    simp only [once,late,run_eq,seen_bad h,h,bind,Except.bind]
  | ok v =>
    have mh : modeRead (view src)=.ok ⟨v,h⟩ := seen_ok h
    have run : (fun _ : Unit => (shared v src text opts.forceRpath).get.map Subtype.val) =
        (fun _ => mipsPathMode v src text (if opts.forceRpath then 15 else 29)) := by
      funext
      exact forget _
    simp only [once,late,run_eq,mh,h,bind,Except.bind,run,fallback_eq]
end CacheMode.Once
#print axioms CacheMode.Once.same
