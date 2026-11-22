import BarePublication
open Patchelf Elf CLI
namespace EnrolledFile
private theorem leftS (x : α) (k : α → FlagRun β) : (pure x >>= k : FlagRun β) = k x := rfl
private theorem getS (k : FlagFileState → FlagRun α) (s : FlagFileState) :
    (get >>= k).run s = (k s).run s := rfl
private theorem liftGood (x : α) : (liftM (IO.ofExcept (Except.ok (ε:=String) x)) : FlagRun α) = pure x := rfl
private theorem clear (bs : ByteArray) (e : ElfFile) : clearVersionsManyBytes bs e [] = .ok .silent := rfl
private theorem remove (bs : ByteArray) (e : ElfFile) : removeNeededManyBytes bs e [] = .ok .silent := rfl
private theorem silent (edit : OldSections.Edit) : flagStep (.ok .silent) edit = pure () := rfl

attribute [local irreducible] flagReplacementFor flagStep flagReplacePathBytes flagDropResolutionCache ClassView.separateDebugPath printPathBytes
theorem cacheActions (pairs : List StoredNeeded.Names) (dest : String) (files : Array String) (opts : Options)
    (frame : List ClassView.Span) (s t : FlagFileState) (cb : ReplacementTransport) (moved : List ClassView.ObjectId)
    (named : ((s.parsed.elf.findIdxByName ".dynamic".toUTF8).bind (s.parsed.elf.sections[·]?)).any (·.type == Layout.ShType.SHT_NOBITS) = false)
    (edit : (flagReplacementFor (args pairs dest files) opts (some frame) (some cb)).run s = pure (some moved,t)) :
    (flagRunActionsFor (args pairs dest files) opts false false (some frame) (some cb)).run s = pure (some moved,t) := by
  let a := args pairs dest files
  change (flagRunActionsFor a opts false false (some frame) (some cb)).run s = pure (some moved,t)
  change (flagReplacementFor a opts (some frame) (some cb)).run s = _ at edit
  have has : ∀ key, a.has key = false := fun _ => rfl
  have noAbi : a.value "--set-os-abi"=none := rfl
  have noSoname : a.bytesValue "--set-soname"=none := rfl
  have noInterp : a.bytesValue "--set-interpreter"=none := rfl
  have noPath : a.pathValue "--set-rpath"=none := rfl
  have noAdd : a.pathValue "--add-rpath"=none := rfl
  have noRemove : a.byteStrings "--remove-needed"=[] := rfl
  have noNeed : a.byteStrings "--add-needed"=[] := rfl
  have noVersion : a.byteStrings "--clear-symbol-version"=[] := rfl
  funext w
  have off (p : Prop) (d : Decidable p) (h : ¬p) : d = .isFalse h := Subsingleton.elim _ _
  conv => lhs; whnf; arg 3; tactic => apply off; change ¬ ((_ && (_ || _)) = true); simp only [has,noSoname,Option.isSome_none,Bool.false_or,Bool.and_false,Bool.false_eq_true,not_false_eq_true]
  have noRequested (b : Bool) : (!b && (a.has "--shrink-rpath" || a.has "--remove-rpath" || (a.pathValue "--set-rpath").isSome || (a.pathValue "--add-rpath").isSome)) = false := by
    simp only [has,noPath,noAdd,Option.isSome_none,Bool.false_or,Bool.and_false]
  conv => lhs; whnf; arg 3; tactic => apply off; rw [noRequested]; decide
  conv => lhs; whnf; arg 3; tactic => apply off; rw [noRequested]; decide
  conv => lhs; whnf; arg 3; tactic => apply off; rw [named]; exact Bool.false_ne_true
  conv => lhs; whnf; arg 2; change ((flagReplacementFor a opts (some frame) (some cb)).run s) w; rw [edit]; whnf
  conv => lhs; whnf; arg 2; rw [noVersion,clear,silent]; whnf
  rfl
end EnrolledFile
