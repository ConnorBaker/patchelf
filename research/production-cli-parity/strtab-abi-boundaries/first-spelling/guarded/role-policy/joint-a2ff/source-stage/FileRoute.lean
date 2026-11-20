import Fallback
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI Patchelf.Research.GeneralRemoval
namespace FirstStage

theorem restoreClean (src dst : ByteArray) (pe : ParsedElf)
    (body : (FileTrailer.split src pe.elf).body = src)
    (holes : ((FileTrailer.split src pe.elf).holes.filter (FileTrailer.hasData src)).isEmpty = true) :
    FileTrailer.restore src pe.elf (FileTrailer.split src pe.elf) dst = .ok dst := by
  unfold FileTrailer.restore
  simp only [body,holes,beq_self_eq_true,Bool.and_self]
  split
  · rename_i equal
    cases src with | mk a =>
      cases dst with | mk b =>
        change (b == a) = true at equal
        cases (beq_iff_eq.mp equal); rfl
  · rfl

theorem fileRoute (m : Bool) (dest : String) (path src out : ByteArray) (file : System.FilePath) (pe next : ParsedElf)
    (w₀ w₁ : Void IO.RealWorld) (opened : IO.FS.readBinFile file w₀ = .ok src w₁)
    (foreign : (src[4]? == some 1 || src[5]? == some 2) = false)
    (alt : setClassPath src path m none 4096 false = .error why)
    (parsed : parse src = .ok pe) (names : commandSectionNames pe.elf = .ok ())
    (kind : pe.elf.header.objType = 3) (body : (FileTrailer.split src pe.elf).body = src)
    (holes : ((FileTrailer.split src pe.elf).holes.filter (FileTrailer.hasData src)).isEmpty = true)
    (actions : (flagRunActions (setArgs m path dest) (setOpts m dest)).run (start src pe) =
      pure ((),⟨⟨out,next,#[],none⟩,none,none⟩))
    (valid : validateBytes out = .ok ()) :
    flagFile (setArgs m path dest) (setOpts m dest) file w₀ =
      (publishPathFile (setArgs m path dest) (setOpts m dest) file src out : IO Unit) w₁ := by
  have restored := restoreClean src out pe body holes
  unfold flagFile
  change EST.bind (IO.FS.readBinFile file) _ w₀ = _
  simp only [EST.bind,opened]
  cases m <;> simp [setArgs,setOpts,start] at actions <;>
    simp [setArgs,setOpts,FlagArgs.has,FlagArgs.bytesValue,FlagArgs.pathValue,
      classFlags,List.lookup,foreign,alt,parsed,names,kind,body,actions,restored,valid,IO.ofExcept,
      Except.mapError,pb]

end FirstStage
#print axioms FirstStage.fileRoute
