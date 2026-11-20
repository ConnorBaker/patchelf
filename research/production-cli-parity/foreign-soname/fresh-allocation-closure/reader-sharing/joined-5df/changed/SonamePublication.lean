import ForeignIngress
import SonameDash
namespace Patchelf.Research.SonamePublication
open Patchelf Elf CLI Research.OutputAction
open StoredNeeded

def args (raw : ByteArray) (dest : String) : FlagArgs :=
  {values := [("--output",.inl dest),("--set-soname",.inr raw)], files := #["input.elf"]}

def opts (dest : String) (debug : Bool) : Options := {debug,outputPath := some ⟨dest⟩}
def argv (word dest : String) := ["--set-soname",word,"--output",dest,"input.elf"]

private theorem left {α β : Type} (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
private theorem unitEnd (a : IO Unit) : (do a; pure ()) = a := by
  funext w
  change EST.bind a _ w = _
  cases h : a w with
  | error e w' => simp only [EST.bind,h]
  | ok u w' => cases u; simp only [EST.bind,h]; rfl

theorem parsed (word dest : String) (process : Bool) (literal : dest.startsWith "@" = false) :
    parseFlagArgs (argv word dest) {} process = (do
      let raw ← resolvePathValue word 2 process
      return .files (args raw dest)) := by
  simp [argv,args,parseFlagArgs,parseFlagArgs.go,switches,operands,resolveValue,literal,
    FlagArgs.value,FlagArgs.pathValue,FlagArgs.has,List.lookup,left]

/-- This source family excludes the MIPS o32 personality enrolled at publication. -/
def otherMachine (src : ByteArray) : Bool :=
  !(src[4]? == some 1 && (src[7]? == some 0 || src[7]? == some 3) &&
    (ClassView.Format.mk false (src[5]? == some 2)).field src
      (ClassView.Format.mk false (src[5]? == some 2)).header 0 .machine == 8)

open ClassView in
theorem other_of_format {src : ByteArray} {f : Format} (id : identify src = .ok f)
    (machine : f.field src f.header 0 .machine ≠ 8) : otherMachine src = true := by
  by_cases cls : src[4]? = some 1
  · cases ord : src[5]? with
    | none => simp [identify,cls,ord,bind,Except.bind] at id; split at id <;> contradiction
    | some x =>
      have shape : f = ⟨false,x == 2⟩ := by
        simp [identify,cls,ord,bind,Except.bind] at id
        split at id <;> simp_all [Pure.pure,Except.pure]
        split at id <;> simp_all
      subst f
      simp [otherMachine,cls,ord,machine]
  · simp [otherMachine,cls]

theorem otherMachine_retain (h : otherMachine src = true) (act : Option (Array (Nat × ByteArray) → Array (Nat × ByteArray))) :
    ClassView.retainMipsRoles src dst act = .ok () := by
  unfold otherMachine at h
  by_cases abi : (src[4]? == some 1 && (src[7]? == some 0 || src[7]? == some 3)) = true
  · simp only [abi,Bool.true_and,Bool.not_eq_true'] at h
    simp [ClassView.retainMipsRoles, abi, h, bind, Except.bind] <;> rfl
  · simp [ClassView.retainMipsRoles, abi] <;> rfl

private theorem publish (raw src out : ByteArray) (dest : String) (debug : Bool)
    (other : otherMachine src = true)
    (cache : (noRuntimeCache src.size).run src = .ok ((),ss))
    (fresh : (noRuntimeCache out.size).run out = .ok ((),tt)) :
    publishPathOrNeeded (args raw dest) (opts dest debug) "input.elf" src out =
      writeOutput ⟨dest⟩ out := by
  have base : publishFlagFile (args raw dest) (opts dest debug) "input.elf" src out =
        writeOutput ⟨dest⟩ out := by
    simp [publishFlagFile,writeOutput,args,opts,FlagArgs.editsSearchPath,FlagArgs.pathValue,
      FlagArgs.has,FlagArgs.value,FlagArgs.bytesValue,List.lookup,left]
  have path : publishPathFile (args raw dest) (opts dest debug) "input.elf" src out =
        writeOutput ⟨dest⟩ out := by
    simp [publishPathFile,base,otherMachine_retain (dst := out) other,IO.ofExcept,left,show (args raw dest).pathValue "--set-rpath" = none from rfl,unitEnd,
      Id.run,show (pure out : Id ByteArray) = out from rfl]
  by_cases c : (((src[4]? == some 1 || src[5]? == some 2) && src != out) = true)
  all_goals
    simp only [publishPathOrNeeded,c,↓reduceIte,List.forIn_cons,List.forIn_nil,cache,fresh,IO.ofExcept,
      show (args raw dest).editsSearchPath = false from rfl,
      show (args raw dest).replacements.isEmpty = true from rfl,Bool.not_true,Bool.false_eq_true,left,path]

set_option linter.unusedSimpArgs false in
theorem file_at (raw src out : ByteArray) (dest : String) (debug : Bool)
    (w w' : Void IO.RealWorld) (read : IO.FS.readBinFile "input.elf" w = .ok src w')
    (foreign : (src[4]? == some 1 || src[5]? == some 2) = true)
    (viewed : ClassView.view src = .ok v) (shared : v.objType = 3)
    (linked : v.dynamicStrings src = .ok refs)
    (changed : ClassView.setClassSoname src raw 4096 false = .ok out)
    (other : otherMachine src = true)
    (cache : (noRuntimeCache src.size).run src = .ok ((),ss))
    (fresh : (noRuntimeCache out.size).run out = .ok ((),tt)) :
    flagFile (args raw dest) (opts dest debug) "input.elf" w = writeOutput ⟨dest⟩ out w' := by
  let a := args raw dest
  have fast : ((src[4]? == some 1 || src[5]? == some 2) && (a.bytesValue "--set-soname").isSome &&
      a.renames.isEmpty && a.flags.all (fun key => ["--debug","--no-sort","--no-clobber-old-sections",
        "--force-rpath","--print-soname","--print-rpath","--print-needed","--remove-rpath"].contains key) &&
      a.values.all (fun (key,_) => ["--set-soname","--set-rpath","--set-interpreter","--add-needed","--remove-needed",
        "--output","--page-size"].contains key)) = true := by rw [foreign]; rfl
  have readBind (k : ByteArray → IO Unit) : (IO.FS.readBinFile "input.elf" >>= k) w = k src w' := by
    change EST.bind (IO.FS.readBinFile _) k w = _
    simp only [EST.bind,read]
  rw [flagFile,readBind]
  simp only [show (args raw dest).has "--remove-rpath" = false from rfl, Bool.false_and, Bool.false_eq_true, if_false]
  rw [if_pos fast]
  have repl (b : ByteArray) : replaceForeignNeeded (args raw dest) b = pure b := rfl
  have add : ClassView.nameSet ((args raw dest).byteStrings "--add-needed") = [] := by simp [ClassView.nameSet,FlagArgs.byteStrings,args]
  have no (k : String) : (args raw dest).has k = false := rfl
  simp only [no, show (args raw dest).pathValue "--set-rpath" = none from rfl,
    show (args raw dest).bytesValue "--set-interpreter" = none from rfl,
    show (args raw dest).bytesValue "--remove-needed" = none from rfl,
    show (args raw dest).bytesValue "--set-soname" = some raw from rfl,add,
    show (args raw dest).replacements = [] from rfl,show (opts dest debug).pageSize = none from rfl,
    ite_self,Option.map_none,Option.filter_none,Option.isSome_none,Bool.or_false,Option.getD_some,
    Option.getD_none,List.foldl_nil,List.reverse_nil,List.forIn_nil,List.isEmpty_nil,Bool.false_and,
    Bool.false_or,Bool.true_or,Bool.false_eq_true,if_false,if_true,left,repl]
  simp only [viewed,IO.ofExcept,left,shared,beq_self_eq_true,if_true,linked,changed,publish raw src out dest debug other cache fresh]
  change (writeOutput ⟨dest⟩ out >>= pure) w' = _
  rw [show (writeOutput ⟨dest⟩ out >>= pure) = writeOutput ⟨dest⟩ out from by
    funext k; change EST.bind _ _ k = _; cases h : writeOutput ⟨dest⟩ out k <;> simp only [EST.bind,h] <;> rfl]

-- The continuation equalities are the same per-run argument used by ForeignIngress.
private theorem afterIO (x : IO α) (f g : α → IO β) (w : Void IO.RealWorld)
    (eq : ∀ v w', x w = .ok v w' → f v w' = g v w') : (x >>= f) w = (x >>= g) w := by
  change EST.bind _ _ _ = EST.bind _ _ _
  cases h : x w with
  | ok v w' => simpa only [EST.bind,h] using eq v w' h
  | error e w' => simp only [EST.bind,h]

private theorem sameThen {x y : IO α} (k : α → IO β) (w : Void IO.RealWorld)
    (eq : x w = y w) : (x >>= k) w = (y >>= k) w := by
  change EST.bind _ _ _ = EST.bind _ _ _
  simp only [EST.bind,eq]

private theorem sameCatch {x y : IO α} (k : IO.Error → IO α) (w : Void IO.RealWorld)
    (eq : x w = y w) : (tryCatch x k) w = (tryCatch y k) w := by
  change EST.tryCatch _ _ _ = EST.tryCatch _ _ _
  simp only [EST.tryCatch,eq]

theorem main_output_at (word dest : String) (raw src out : ByteArray)
    (initial entered : Void IO.RealWorld)
    (resolved : resolvePathValue word 2 true initial = .ok raw entered)
    (literal : dest.startsWith "@" = false) (named : dest ≠ "")
    (reached : NeededPublic.Reached src entered)
    (foreign : (src[4]? == some 1 || src[5]? == some 2) = true)
    (viewed : ClassView.view src = .ok v) (shared : v.objType = 3)
    (roles : v.stringRoles src = .ok before)
    (changed : ClassView.setClassSoname src raw 4096 false = .ok out)
    (other : otherMachine src = true)
    (cache : (noRuntimeCache src.size).run src = .ok ((),ss)) (fresh : (noRuntimeCache out.size).run out = .ok ((),tt)) :
    main (argv word dest) initial = NeededPublic.command dest out entered := by
  let a := args raw dest
  have linked : ∃ refs, v.dynamicStrings src = .ok refs := by
    unfold ClassView.View.stringRoles at roles
    cases h : v.dynamicStrings src with
    | error why => simp [h,bind,Except.bind] at roles
    | ok refs => exact ⟨refs,rfl⟩
  obtain ⟨refs,hl⟩ := linked
  have dash : "--set-soname".startsWith "-" = true := literal_dash
  have selected : main (argv word dest) = runFlags (argv word dest) true := by
    simp only [argv,main,dash,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    rfl
  have parsedAt : parseFlagArgs (argv word dest) {} true initial = .ok (.files a) entered := by
    rw [parsed _ _ _ literal]
    change EST.bind _ _ _ = _
    simp only [EST.bind,resolved]
    rfl
  rw [selected,run_parsed_at _ a dest initial entered rfl parsedAt rfl named]
  unfold parsedCommand NeededPublic.command
  simp only [show a.has "--debug" = false from rfl,show a.has "--force-rpath" = false from rfl,
    show a.value "--page-size" = none from rfl,Option.bind_none,Bool.false_or,
    show a.files = #["input.elf"] from rfl,← Array.forIn_toList,List.forIn_cons,List.forIn_nil]
  apply sameThen
  apply sameCatch
  apply afterIO
  intro setting w₁ env
  apply afterIO
  intro _ w₂ enabled
  apply sameThen
  apply sameThen
  apply afterIO
  intro _ w₃ logged
  apply sameThen
  cases read : IO.FS.readBinFile "input.elf" w₃ with
  | error e w₄ =>
    unfold flagFile NeededPublic.readOutput
    change EST.bind (IO.FS.readBinFile _) _ w₃ = EST.bind (IO.FS.readBinFile _) _ w₃
    simp only [EST.bind,read]
  | ok bytes w₄ =>
    have same := reached setting w₁ w₂ w₃ bytes w₄ env enabled logged read
    subst bytes
    change flagFile a (opts dest setting.isSome) "input.elf" w₃ = _
    rw [file_at raw src _ dest setting.isSome _ _ read foreign viewed shared hl changed other cache fresh]
    unfold NeededPublic.readOutput
    change _ = EST.bind (IO.FS.readBinFile _) _ w₃
    simp only [EST.bind,read]

theorem main_at (word dest : String) (raw src : ByteArray) (ws : Words)
    (initial entered : Void IO.RealWorld)
    (resolved : resolvePathValue word 2 true initial = .ok raw entered)
    (literal : dest.startsWith "@" = false) (named : dest ≠ "")
    (reached : NeededPublic.Reached src entered)
    (foreign : (src[4]? == some 1 || src[5]? == some 2) = true)
    (viewed : ClassView.view src = .ok v) (shared : v.objType = 3)
    (roles : v.stringRoles src = .ok before)
    (changed : ClassView.setClassSoname src raw 4096 false = .ok (emit src ws))
    (other : otherMachine src = true)
    (cache : (noRuntimeCache src.size).run src = .ok ((),ss)) (lic : Licensed src ws ss) :
    main (argv word dest) initial = NeededPublic.command dest (emit src ws) entered := by
  apply main_output_at word dest raw src (emit src ws) initial entered resolved literal named reached foreign viewed shared roles changed other cache
  simpa only [emit_size] using (noRuntimeCache src.size).replay cache (fun _ h => emit_read lic h)

#print axioms main_output_at
#print axioms main_at
end Patchelf.Research.SonamePublication
