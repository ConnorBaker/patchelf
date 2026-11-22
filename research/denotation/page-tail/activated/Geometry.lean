import Patchelf.Elf.MappedPathSet
open Patchelf.Elf Patchelf.Elf.ClassView
namespace ActivatedGeometry

private def layer (opened : Bool) (pos file mem flags : Nat) : LoadPages :=
  activePages opened 4096 fun
    | .address | .offset => pos
    | .fileSize => file
    | .memorySize => mem
    | .flags => flags
    | _ => 0

private def atVA (ls : List LoadPages) (n : Nat) : Int :=
  match initialByte ls n with
  | .file o => o
  | .zero => -1
  | .missing => -2

/-- The cell after the declared memory, still in the partial mapped file page. -/
example : [false,true].map (fun d => atVA [layer d 0 13 18 6] 18) = [-1,18] := by decide
example : [false,true].map (fun d => atVA [layer d 0 13 18 4] 17) = [17,-1] := by decide
example : [false,true].map (fun d => atVA [layer d 0 13 13 4] 18) = [18,18] := by decide
example : [4096,4097].map (fun endVA => atVA [layer true 0 13 endVA 4] 4095) = [-1,-1] := by decide
example : [4096,4097].map (fun endVA => atVA [layer false 0 13 endVA 4] 4096) = [-2,-1] := by decide
/-- Zero-size and unaligned zero-file loads have different mapping commands. -/
example : [false,true].map (fun d => atVA [layer d 42 0 9 4] 41) = [-1,41] := by decide
example : [false,true].map (fun d => atVA [layer d 42 0 9 4] 44) = [-1,-1] := by decide
example : [false,true].map (fun d => atVA [layer d 42 0 0 4] 44) = [-2,44] := by decide
example : [false,true].map (fun d => atVA [layer d 4096 0 0 4] 4096) = [-2,-2] := by decide
/-- Later mapped pages override a prior zero; a later zero overrides a prior file.
    An unreadable winning LOAD returns the reader's inaccessible result. -/
example : let a := layer true 0 13 5000 4
          let b := layer false 4096 20 20 4
          [atVA [a,b] 4100, atVA [b,a] 4100, atVA [a,layer false 4096 20 20 1] 4100] =
            [4100,-1,-2] := by decide
end ActivatedGeometry
