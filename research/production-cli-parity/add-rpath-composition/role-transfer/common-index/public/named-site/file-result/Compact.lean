import Prepare
open Patchelf Elf CLI
namespace RoleAppend
private theorem ioLeft (x : α) (f : α → IO β) : (pure x >>= f) = f x := rfl
private theorem catchPure (x : α) (h : IO.Error → IO α) : tryCatch (pure x : IO α) h = pure x := rfl
attribute [local irreducible] preferredPathOutput ordinaryPathBody pathOrNeededBytes commitPrepared pathBytes
  movedPublication? parse addPathRequest? storedRoleAppend classActions

theorem chosenFile (q : Offer src arg out dest file) (pe : ParsedElf)
    (w w' : Void IO.RealWorld) (read : IO.FS.readBinFile ⟨file⟩ w=.ok src w')
    (wide : src[4]?=some 2) (little : src[5]?=some 1)
    (parsed : parse src=.ok pe) (names : commandSectionNames pe.elf=.ok ()) (kind : pe.elf.header.objType=3)
    (why : String) (prior : ordinaryPathBody (args arg dest file) (options dest) src false pe = throw (.userError why)) :
    flagFile (args arg dest file) (options dest) ⟨file⟩ w =
      commitPrepared (args arg dest file) (options dest) ⟨file⟩ src (out,none) w' := by
  let a := args arg dest file
  let opts := options dest
  have old : q.original.elf=pe.elf := by
    have eq' := q.original.parsed
    rw [parsed] at eq'
    exact (Except.ok.inj eq').symm
  have original : ordinaryPathInput a src = pure pe := by
    simp [ordinaryPathInput,parsed,Except.mapError,names,kind,IO.ofExcept,ioLeft]
  have notMips : ClassView.linuxMips32 src=false := by simp [ClassView.linuxMips32,wide]
  have chosen := q.chosen
  have ready := q.ready
  rw [old] at chosen ready
  change flagFile a opts ⟨file⟩ w=_
  conv => lhs; whnf; arg 2; rw [read]
  have off (b : Bool) (no : ¬b=true) : instDecidableEqBool b true = .isFalse no := Subsingleton.elim _ _
  have on (b : Bool) (yes : b=true) : instDecidableEqBool b true = .isTrue yes := Subsingleton.elim _ _
  repeat' (conv =>
    lhs; whnf; arg 3
    tactic =>
      first
      | apply off; solve | simp [wide,little,FlagArgs.ordinaryPathSet,FlagArgs.has,FlagArgs.pathValue,FlagArgs.bytesValue,List.lookup,notMips,a,args]
      | apply on; solve | simp [wide,little,FlagArgs.ordinaryPathSet,FlagArgs.has,FlagArgs.pathValue,FlagArgs.bytesValue,List.lookup,notMips,a,args])
  conv => lhs; whnf; arg 2; rw [original,catchPure]; whnf
  conv => lhs; whnf; arg 2; rw [prior]; whnf
  conv => lhs; whnf; arg 3; tactic => apply on; simp [wide,little]
  conv => lhs; whnf; arg 2; rw [chosen]
  conv => lhs; whnf; arg 2; rw [ready]
  rw [prior]
  change EST.bind (commitPrepared a opts ⟨file⟩ src (out,none)) _ w' = _
  cases h : commitPrepared a opts ⟨file⟩ src (out,none) w' <;> simp only [EST.bind,h] <;> rfl
end RoleAppend
#print axioms RoleAppend.chosenFile
