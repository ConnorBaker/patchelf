import Patchelf.Elf.PathSymbolNames
open Patchelf.Elf.ClassView
example : [1,14,15,29,0x6ffffefa,0x6ffffefb,0x6ffffefc,0x7ffffffd,0x7fffffff].all pathStringTag = true := by decide
example : [0,2,3,4,5,6,7,8,9,10,11,12,13,16,17,18,19,20,21,22,23,24,25,26,27,28,30,0x6ffffffb].any pathStringTag = false := by decide
example : pathRoleStrings ⟨#[0,88,0]⟩ #[(10,999),(21,999)] = .ok #[] := by rfl
example : pathRoleStrings ⟨#[0,88,0]⟩ #[(0x7fffffff,3)] = .error "invalid retained dynamic string" := by rfl
example : pathRoleStrings ⟨#[0,88,0]⟩ #[(29,3)] = .ok #[(29,none)] := by rfl
#eval (pathRoleStrings ⟨#[0,88,0]⟩ #[(0x7fffffff,1)]).toOption == some #[(0x7fffffff,some ⟨#[88]⟩)]
