import NativeStep
import GeneralRemoval
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI Patchelf.Research.GeneralRemoval
namespace FirstStage

def setArgs (m : Bool) (path : ByteArray) (destination : String) : FlagArgs :=
  { flags := if m then ["--force-rpath"] else [], values := [("--set-rpath",.inr path),("--output",.inl destination)] }
def setOpts (m : Bool) (destination : String) : Options := {forceRpath := m,outputPath := some ⟨destination⟩}

theorem newBytes (src out path : ByteArray) (m : Bool)
    (source : (do let v ← view src; v.dynamicStrings src) = .ok #[])
    (target : (do let v ← view out; v.dynamicStrings out) = .ok #[(pathCode m,path)]) :
    (out == src) = false := by
  cases src with | mk a =>
    cases out with | mk b =>
      change (b == a) = false
      apply beq_eq_false_iff_ne.mpr
      rintro rfl
      rw [source] at target
      have len := congrArg Array.size (Except.ok.inj target)
      contradiction

theorem takePath (o : Options) (path src out : ByteArray) (pe : ParsedElf)
    (singleton : ((pe.elf.dynamic.getD #[]).countP DynEntry.isRpathish > 1) = False)
    (handled : replacePathRowsBytes o src pe.elf path = .ok (.bytes out))
    (different : (out == src) = false) (forward : (ProgramEditSource.ofInput src pe).step out true = .ok next) :
    (flagReplacePathBytes o path).run (start src pe) = pure ((),⟨next,none,none⟩) := by
  have applyStep := Patchelf.Research.GeneralRemoval.step (frame:=none) different forward
  simp only [flagReplacePathBytes,StateT.run_bind,StateT.run_get,pb]
  dsimp only [start,ProgramEditSource.ofInput]
  simp only [singleton,if_false,handled]
  exact applyStep

theorem performed (m : Bool) (dest : String) (path src : ByteArray) (pe : ParsedElf) (next : ProgramEditSource)
    (named : ((pe.elf.findIdxByName ".dynamic".toUTF8).bind (pe.elf.sections[·]?)).any (·.type == Layout.ShType.SHT_NOBITS) = false)
    (rp : Run.dynStrings pe.elf .runpath = .ok []) (op : Run.dynStrings pe.elf .rpath = .ok [])
    (nonempty : path.isEmpty = false) (cache : ResolutionCache.prepareEdit src pe.elf = .ok (src,indices,none))
    (pathDone : (flagReplacePathBytes (setOpts m dest) path).run (start src pe) = pure ((),⟨next,none,none⟩)) :
    (flagRunActions (setArgs m path dest) (setOpts m dest)).run (start src pe) = pure ((),⟨next,none,none⟩) := by
  have dropped := Patchelf.Research.GeneralRemoval.drop cache
  dsimp only [start,ProgramEditSource.ofInput] at dropped pathDone
  have last (xs : List ByteArray) : ((fun x : List ByteArray => x.getLast?) <$> liftM (pure xs : IO _) : FlagRun _) = pure xs.getLast? := rfl
  have noNeeded (b : ByteArray) (e : ElfFile) : (removeNeededManyBytes b e []).mapError CliError.message = .ok .silent := rfl
  have noVersions (b : ByteArray) (e : ElfFile) : clearVersionsMany b e [] = .ok .silent := rfl
  have silent : flagStep (.ok .silent) .clearVersion = pure () := rfl
  simp at named
  have different : ((none : Option ByteArray) != some path) = true := rfl
  cases m <;> simp [setOpts] at pathDone <;>
    simp [flagRunActions,setArgs,setOpts,FlagArgs.has,FlagArgs.bytesValue,FlagArgs.value,FlagArgs.pathValue,FlagArgs.byteStrings,
      FlagArgs.strings,List.lookup,StateT.run_bind,StateT.run_pure,StateT.run_get,start,ProgramEditSource.ofInput,named,
      flagDynStrings,rp,op,dropped,pathDone,ioOk,pb,last,noNeeded,noVersions,silent,nonempty,different]
end FirstStage
#print axioms FirstStage.performed
