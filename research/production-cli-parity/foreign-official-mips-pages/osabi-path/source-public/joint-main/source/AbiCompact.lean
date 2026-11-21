import Patchelf.CLI.Flags
import Init.Data.String.Lemmas.Modify
open Patchelf Patchelf.Elf Patchelf.CLI
namespace GroupDispatch
set_option cbv.warning false
set_option maxRecDepth 16384
local macro "lower_ascii" : tactic => `(tactic| (apply String.toList_inj.mp; rw [String.toLower,String.toList_map]; cbv))
private def codes : List (String × UInt8) :=
  [("system-v", 0), ("sysv", 0), ("gnu", 3), ("gnu-hurd", 4), ("hurd", 4)] ++
  abiNames.map (fun (n,v) => (v.toLower,n))
private theorem codes_linux : codes.lookup "linux" = some 3 := by
  unfold codes abiNames
  have hSystemV : "System V".toLower = "system v" := by lower_ascii
  have hHPUX : "HP-UX".toLower = "hp-ux" := by lower_ascii
  have hNetBSD : "NetBSD".toLower = "netbsd" := by lower_ascii
  have hLinux : "Linux".toLower = "linux" := by lower_ascii
  simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  rw [hSystemV,hHPUX,hNetBSD,hLinux]
  decide
theorem linux : flagAbi "Linux" = pure (OsAbi.ofByte 3) := by
  unfold flagAbi
  dsimp only
  rw [show (("Linux".toSlice.dropWhile (fun c => c.isWhitespace || c.toNat == 11 || c.toNat == 12)).dropEndWhile (fun c => c.isWhitespace || c.toNat == 11 || c.toNat == 12)).toString = "Linux" by cbv]
  have h : "Linux".toLower="linux" := by lower_ascii
  rw [h]
  have c := codes_linux
  unfold codes at c
  dsimp only at c
  rw [c]
private theorem codes_sysv : codes.lookup "sysv" = some 0 := by
  decide
theorem sysv : flagAbi "SYSV" = pure (OsAbi.ofByte 0) := by
  unfold flagAbi
  dsimp only
  rw [show (("SYSV".toSlice.dropWhile (fun c => c.isWhitespace || c.toNat == 11 || c.toNat == 12)).dropEndWhile (fun c => c.isWhitespace || c.toNat == 11 || c.toNat == 12)).toString = "SYSV" by cbv]
  have h : "SYSV".toLower="sysv" := by lower_ascii
  rw [h]
  have c := codes_sysv
  unfold codes at c
  dsimp only at c
  rw [c]
end GroupDispatch
#print axioms GroupDispatch.linux
#print axioms GroupDispatch.sysv
