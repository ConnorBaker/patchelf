import Earlier
open Patchelf Elf CLI ClassView MappedPathSet StoredNeeded
namespace RoleAppend
private theorem replaceFail (src : ByteArray) (pe : ParsedElf) (opts : Options) (path : ByteArray) (why : CliError)
    (h : flagPathResult opts (start src pe) path = .error why) :
    (flagReplacePathBytes opts path).run (start src pe) = throw (.userError why.message) := by
  simp only [flagReplacePathBytes,StateT.run_bind,StateT.run_get,ioLeft,h]
  rfl

attribute [local irreducible] flagDropResolutionCache flagReplacePathBytes flagStep Run.dynStrings
    ShrinkPath.shrink separateDebugPath flagPathResult restorePathOutput

theorem refusedActions (src arg : ByteArray) (dest file : String) (pe : ParsedElf) (opts : Options)
    (run : ByteArray) (why : CliError)
    (body : (FileTrailer.split src pe.elf).body = src)
    (named : ((pe.elf.findIdxByName ".dynamic".toUTF8).bind (pe.elf.sections[·]?)).any (·.type == Layout.ShType.SHT_NOBITS) = false)
    (hr : Run.dynStrings pe.elf .runpath = .ok [run]) (hp : Run.dynStrings pe.elf .rpath=.ok [])
    (change' : (some run != some (appendPathComponent run arg)) = true)
    (cache : ResolutionCache.cacheOwner src pe.elf=.ok none)
    (pool : requirePathPool src pe.elf=.error why)
    (existing : (pe.elf.dynstr.any (·.bytes.isEmpty) ||
      (pe.elf.dynamic.getD #[]).any (fun row => row.tag == .strsz && row.value == 0))=false) :
    ordinaryPathBody (args arg dest file) opts src false pe = throw (.userError why.message) := by
  let a := args arg dest file
  have one := replaceFail _ _ _ _ _ (refused src pe opts (appendPathComponent run arg) why pool existing)
  have cache' := drop _ _ cache
  have st (b : ByteArray) : (start b pe).parsed.elf = pe.elf := rfl
  have bts : (start src pe).bytes = src := rfl
  have bad : (flagRunActions a opts false false).run (start src pe) = throw (.userError why.message) := by
    funext w
    have first : ¬(((start src pe).parsed.elf.header.objType == 3 &&
       (a.has "--print-soname" || (a.bytesValue "--set-soname").isSome)) = true) := by
      simp [a,args,FlagArgs.has,FlagArgs.bytesValue,List.lookup]
    have off {p : Prop} (d : Decidable p) (no : ¬p) : d = .isFalse no := Subsingleton.elim _ _
    conv => lhs; whnf; arg 3; rw [off (instDecidableEqBool _ true) first]
    have on (b : Bool) (yes : b = true) : instDecidableEqBool b true = .isTrue yes := Subsingleton.elim _ _
    conv => lhs; whnf; arg 3; tactic => apply on; simp only [st,named,Bool.false_and,Bool.not_false,Bool.true_and]; simp [a,args,FlagArgs.has,FlagArgs.pathValue,List.lookup]
    conv => lhs; whnf; arg 2; simp only [st,flagDynStrings,hr]; whnf
    conv => lhs; whnf; arg 3; tactic => apply on; simp only [st,named,Bool.false_and,Bool.not_false,Bool.true_and]; simp [a,args,FlagArgs.has,FlagArgs.pathValue,List.lookup]
    conv => lhs; whnf; arg 2; simp only [st,flagDynStrings,hp]; whnf
    conv => lhs; whnf; arg 3; tactic => apply off; simp only [st,named,Bool.false_and,Bool.false_eq_true,not_false_eq_true]
    conv => lhs; whnf; arg 3; tactic => apply on; exact change'
    conv => lhs; whnf; arg 2; change (flagDropResolutionCache.run (start src pe)) w; rw [cache']; whnf
    conv =>
      lhs; whnf; arg 3
      tactic =>
        apply on
        change (_ || (!(appendPathComponent run arg).isEmpty || true) && (some run != some (appendPathComponent run arg)))=true
        simp only [Bool.or_true,Bool.true_and,change']
    conv => lhs; whnf; arg 2; change (flagReplacePathBytes opts (appendPathComponent run arg)).run (start src pe) w; rw [one]; whnf
    rfl
  unfold ordinaryPathBody
  simp [a,args,FlagArgs.has,FlagArgs.bytesValue,FlagArgs.pathValue,List.lookup,body,start] at bad ⊢
  rw [bad]
  rfl
end RoleAppend
