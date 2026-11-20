import FirstFlags
import RemovalOutput
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI Patchelf.Research.GeneralRemoval
namespace FirstStage

def opaqueProgram (p : Segment) : Bool :=
  0x60000000 ≤ p.kind && p.kind ≤ 0x6fffffff && p.kind != 0x6474e551 && p.kind != 0x6474e552

theorem emptyPayload (b : ByteArray) (v : View) (reading : view b = .ok v)
    (ordinary : ∀ p ∈ v.segments.toList, opaqueProgram p = false) : osPathPayloads b = .ok #[] := by
  simp only [osPathPayloads,reading,Bind.bind,Except.bind]
  rw [←Array.forIn_toList]
  generalize v.segments.toList = ps at ordinary ⊢
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have skip := ordinary p (by simp)
    unfold opaqueProgram at skip
    simpa only [List.forIn_cons,skip,Bool.false_eq_true,if_false,Bind.bind,Except.bind,pure,Except.pure] using
      ih (fun q hq => ordinary q (by simp [hq]))

theorem noWarning (b out : ByteArray) (v : View) (names : ClassView.Section)
    (reading : view b = .ok v) (chosen : v.sections[v.names]? = some names)
    (clear : ((v.sections.toList.drop 1).any fun s => s.name == 0 ||
      (s.name < names.file.len && b[names.file.pos+s.name]? == some 0)) = false) :
    keptUnnamedSymbol? b out = none := by
  change (view b).toOption.bind (fun (w : View) => (w.sections[w.names]?).bind (fun ns => (guard _ : Option Unit).bind _)) = none
  rw [reading]
  change (v.sections[v.names]?).bind _ = none
  rw [chosen]
  change (guard (((v.sections.toList.drop 1).any fun s => s.name == 0 ||
      (s.name < names.file.len && b[names.file.pos+s.name]? == some 0)) = true) : Option Unit).bind _ = none
  rw [clear]; rfl

theorem publish (m : Bool) (dest : String) (path src out : ByteArray) (file : System.FilePath)
    (native : src[4]? = some 2) (arch : src[18]? = some 183)
    (os : osPathPayloads src = .ok #[]) (ot : osPathPayloads out = .ok #[])
    (warn : keptUnnamedSymbol? src out = none) :
    publishPathFile (setArgs m path dest) (setOpts m dest) file src out = output dest out := by
  have lower : lowerExecHeaders src out 4096 = none := by
    change (guard ((src[16]? == some 2 && src[18]? == some 62) = true) : Option Unit).bind _ = none
    rw [arch]; cases src[16]? == some 2 <;> rfl
  have start : retainStartupTable src out none = .ok out := by
    simp [retainStartupTable,arch,bne,pure,Except.pure]
  have mips : linuxMips32 src = false := by simp [linuxMips32,native]
  have exit (x : IO Unit) : (x >>= fun _ => pure ()) = x := by
    funext w; change EST.bind x _ w = x w; cases h : x w <;> simp only [EST.bind,h] <;> rfl
  have id_pure {α : Type} (x : α) : (pure x : Id α) = x := rfl
  have except_pure {α : Type} (x : α) : (pure x : Except String α) = .ok x := rfl
  have ignoreBind {α β : Type} (x : α) (k : α → β) : (x >>= k : Id β) = k x := rfl
  cases m <;> simp [publishPathFile,publishFlagFile,setArgs,setOpts,FlagArgs.editsSearchPath,
    FlagArgs.has,FlagArgs.value,FlagArgs.bytesValue,FlagArgs.pathValue,List.lookup,ClassView.retainMipsRoles,mips,
    ClassView.checkPathStringRoles,native,lower,start,os,ot,warn,except_ok_bind,output,Id.run,pb,
    id_pure,except_pure,ignoreBind,IO.ofExcept,exit]

end FirstStage
#print axioms FirstStage.publish
