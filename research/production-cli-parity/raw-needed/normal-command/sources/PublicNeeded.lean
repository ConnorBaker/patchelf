import RunCommand
namespace Patchelf.Research.RawNeededCommand
open Elf Elf.ClassView Elf.StoredNeeded CLI

theorem add_command (s : AddSource src text) (spelling dest : String) (process : Bool)
    (initial afterOperand : Void IO.RealWorld) (literalDest : dest.startsWith "@" = false)
    (operand : resolvePathValue spelling 2 process initial = .ok text afterOperand)
    (reached : ReachedSource src afterOperand) :
    runFlags (arguments true spelling dest) process initial =
      publicationCommand true spelling dest process src (emit src s.core.words) initial :=
  command_at true spelling dest process src (emit src s.core.words) text initial afterOperand
    literalDest operand reached (fun opts _ _ read => add_reached s dest opts "input.elf" _ _ read)

theorem remove_command (s : RemoveSource src text) (spelling dest : String) (process : Bool)
    (initial afterOperand : Void IO.RealWorld) (literalDest : dest.startsWith "@" = false)
    (operand : resolvePathValue spelling 2 process initial = .ok text afterOperand)
    (reached : ReachedSource src afterOperand) :
    runFlags (arguments false spelling dest) process initial =
      publicationCommand false spelling dest process src (emit src s.core.plan.words) initial :=
  command_at false spelling dest process src (emit src s.core.plan.words) text initial afterOperand
    literalDest operand reached (fun opts _ _ read => remove_reached s dest opts "input.elf" _ _ read)

theorem remove_noop_command (src text : ByteArray) (plan : NeededRemovalPlan src)
    (prepared : planNeededRemoval src [text] false = .ok plan)
    (unchanged : (keptDynamicStrings [text] false plan.before == plan.before) = true)
    (foreign : (src[4]? == some 1 || src[5]? == some 2) = true) (machine : NonMips src)
    (spelling dest : String) (process : Bool) (initial afterOperand : Void IO.RealWorld)
    (literalDest : dest.startsWith "@" = false)
    (operand : resolvePathValue spelling 2 process initial = .ok text afterOperand)
    (reached : ReachedSource src afterOperand) :
    runFlags (arguments false spelling dest) process initial =
      publicationCommand false spelling dest process src src initial :=
  command_at false spelling dest process src src text initial afterOperand literalDest operand reached
    (fun opts _ _ read => remove_noop_reached dest opts "input.elf" src text plan
      prepared unchanged foreign machine _ _ read)

theorem add_observations (s : AddSource src text) :
    (do let v ← view src; v.stringRoles src) = .ok s.core.effect.before ∧
    (do let v ← view (emit src s.core.words); v.stringRoles (emit src s.core.words)) =
      .ok (s.core.effect.before.map (addedDynamicStrings [text])) := by
  constructor
  · simp [s.core.selected,s.core.effect.source,bind,Except.bind]
  · simp [s.core.effect.targetView,s.core.effect.target,bind,Except.bind]

theorem remove_observations (s : RemoveSource src text) :
    (do let v ← view src; v.stringRoles src) = .ok s.core.effect.before ∧
    (do let v ← view (emit src s.core.plan.words); v.stringRoles (emit src s.core.plan.words)) =
      .ok (s.core.effect.before.map (keptDynamicStrings [text] false)) := by
  constructor
  · simp [s.core.plan.selected,s.core.effect.source,bind,Except.bind]
  · simp [s.core.effect.targetView,s.core.effect.target,bind,Except.bind]

theorem useful_add_command (admit : (qualifyAdd src text).isOk = true) :
    ∃ s : AddSource src text, qualifyAdd src text = .ok s ∧
      ∀ spelling dest process initial afterOperand,
      dest.startsWith "@" = false →
      resolvePathValue spelling 2 process initial = .ok text afterOperand →
      ReachedSource src afterOperand →
      runFlags (arguments true spelling dest) process initial =
        publicationCommand true spelling dest process src (emit src s.core.words) initial := by
  cases q : qualifyAdd src text with
  | error e => simp [q,Except.isOk,Except.toBool] at admit
  | ok s => exact ⟨s,rfl,add_command s⟩

theorem useful_remove_command (admit : (qualifyRemove src text).isOk = true) :
    ∃ s : RemoveSource src text, qualifyRemove src text = .ok s ∧
      ∀ spelling dest process initial afterOperand,
      dest.startsWith "@" = false →
      resolvePathValue spelling 2 process initial = .ok text afterOperand →
      ReachedSource src afterOperand →
      runFlags (arguments false spelling dest) process initial =
        publicationCommand false spelling dest process src (emit src s.core.plan.words) initial := by
  cases q : qualifyRemove src text with
  | error e => simp [q,Except.isOk,Except.toBool] at admit
  | ok s => exact ⟨s,rfl,remove_command s⟩

#print axioms remove_noop_command
#print axioms useful_add_command
#print axioms useful_remove_command
#print axioms add_command
#print axioms remove_command
end Patchelf.Research.RawNeededCommand
