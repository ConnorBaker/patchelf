import OriginalRetry
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement VersionWord.Joint
namespace ProviderSource
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
theorem preferred (o : Owner src) (ids : src[4]? = some 1 ∧ src[5]? = some 1)
    (hs : observeRows src = .ok old) (run : foreignReplaceWithSpelling src ps page = .ok dst)
    (ret : observeRows dst = .ok (old.map (rawAction ps))) : checkedProvider src ps page = .ok dst := by
  have rows := hs
  simp only [observeRows,o.header,bind,Except.bind] at rows
  have ck := callback_ok (ps:=ps) (path:=none) hs ret (by simp [goal])
  unfold checkedProvider
  simp only [ids.1,ids.2,bne,beq_self_eq_true,Bool.not_true,Bool.false_or,Bool.false_eq_true,if_false,o.header,
    o.pages,Option.isSome_some,rows,run,bind,Except.bind]
  change (match (do callback src dst none old ps; pure dst) with
    | .ok z => pure z
    | .error why => (providerPathSpelling src none ps (fun out => callback src out none old ps)).mapError (fun _ => why)) = _
  rw [ck]; rfl
end ProviderSource
