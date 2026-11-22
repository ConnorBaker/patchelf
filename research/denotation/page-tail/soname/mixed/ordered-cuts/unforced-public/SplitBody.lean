import Earlier
open Patchelf Elf CLI ClassView MappedPathSet
namespace BareRunpath

def initial (b : ByteArray) (pe : ParsedElf) : FlagFileState := ⟨ProgramEditSource.ofInput b pe,none,none⟩

def writing (o : Options) (st : FlagFileState) (raw : ByteArray) (page : Option Nat) : Except String ByteArray := do
  match ← (flagPathResult {o with pageSize:=page} st raw).mapError CliError.message with
  | .bytes bytes => return bytes
  | _ => throw "expected search-path bytes"

private theorem left (x : α) (f : α → IO β) : (pure x >>= f)=f x := rfl
private theorem ioOk (x : α) : IO.ofExcept (Except.ok x : Except String α)=pure x := rfl
private theorem stopped (msg : IO.Error) (k : α→IO β) : ((throw msg : IO α) >>= k)=throw msg := rfl
private theorem liftRun (x : IO α) (st : σ) : (liftM x : StateT σ IO α).run st = do return (← x,st) := rfl

attribute [local irreducible] ProgramEditSource.step OldSections.retain parse ResolutionCache.prepareEdit ResolutionCache.removeWithProgramMap

attribute [local irreducible] PathOccurrences.Evidence.place pathNameSource PathOccurrences.goal
  flagPathResult flagDropResolutionCache ResolutionCache.cacheOwner flagStep
  separateOrdinaryPool
theorem rejectedAction (src raw : ByteArray) (d f : String) (o : Options) (pe : ParsedElf)
    (named : ((pe.elf.findIdxByName ".dynamic".toUTF8).bind (pe.elf.sections[·]?)).any (·.type == Layout.ShType.SHT_NOBITS)=false)
    (rp : Run.dynStrings pe.elf .runpath=.ok runpaths) (op : Run.dynStrings pe.elf .rpath=.ok rpaths)
    (elected : PathOccurrences.evidence src raw o.forceRpath=.ok (.registered (some s)))
    (goal : PathOccurrences.goal src s raw o.forceRpath=.ok expected)
    (changed : (MappedPathSet.normalize s.meaning != expected)=true)
    (drop : flagDropResolutionCache.run (initial src pe) = pure ((),initial src pe))
    (denied : (PathOccurrences.Evidence.registered (some s)).place src raw o.forceRpath o.pageSize
      (writing o (initial src pe) raw)=.error why) :
    (flagRunActions (args raw d f) o false false).run (initial src pe)=throw (IO.userError why) := by
  have same : (src==src)=true := by cases src with | mk data => change (data == data)=true; simp
  have last (xs : List ByteArray) : ((fun ys : List ByteArray => ys.getLast?) <$> liftM (pure xs : IO _) : FlagRun _) = pure xs.getLast? := rfl
  simp at named
  unfold writing at denied
  dsimp only [initial,ProgramEditSource.ofInput] at drop denied
  simp [flagRunActions,args,FlagArgs.has,FlagArgs.bytesValue,FlagArgs.value,FlagArgs.pathValue,
    FlagArgs.byteStrings,List.lookup,StateT.run_bind,StateT.run_pure,StateT.run_get,
    initial,ProgramEditSource.ofInput,named,flagDynStrings,rp,op,left,last,
    elected,goal,changed,IO.ofExcept]
  split <;> simp only [StateT.run_bind,StateT.run_pure,StateT.run_get,left,drop,same,
    if_true,liftRun]
  all_goals erw [denied]
  all_goals rfl
end BareRunpath
