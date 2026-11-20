import StopQualified
import TrailerAdmission

namespace Patchelf.Research.StopQualified
open Elf CLI ClassView StoredNeeded RuntimePathStop

structure Witness (src : ByteArray) where
  pe : ParsedElf
  r : Read
  evidence : Resources src pe r

private def fact (p : Prop) [Decidable p] (error : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error error

private def obtained (q : Except ε α) (error : String) : Except String {x // q = .ok x} :=
  match q with
  | .ok x => .ok ⟨x,rfl⟩
  | .error _ => .error error

private def emptyRead (q : Except ε (List α)) : Except String (PLift (q = .ok [])) :=
  match q with
  | .ok [] => .ok ⟨rfl⟩
  | _ => .error "runtime cache"

def witness (src : ByteArray) : Except String (Witness src) := do
  let ⟨pe,hparse⟩ ← obtained (parse src) "native parse"
  let ⟨r,hread⟩ ← obtained (read src) "runtime path reader"
  let prior ← fact ((StoredRunpath.read src).isOk = false) "preferred reader succeeded"
  let native ← fact ((src[4]? == some 1 || src[5]? == some 2) = false) "foreign ELF"
  let notX86 ← fact ((src[18]? == some 62) = false) "x86 machine"
  let notMips ← fact (linuxMips32 src = false) "MIPS machine"
  let ⟨(),names⟩ ← obtained (commandSectionNames pe.elf) "section names"
  let kind ← fact (pe.elf.header.objType = 3) "object type"
  let named ← fact (((pe.elf.findIdxByName ".dynamic".toUTF8).bind (pe.elf.sections[·]?)).any
    (·.type == Layout.ShType.SHT_NOBITS) = false) "NOBITS dynamic"
  let runpath ← fact ((Run.dynStrings pe.elf .runpath).isOk = true) "named RUNPATH"
  let rpath ← fact ((Run.dynStrings pe.elf .rpath).isOk = true) "named RPATH"
  let noOwner ← fact (pe.elf.findIdxByName ResolutionCache.sectionName.toUTF8 = none) "named cache"
  let notes ← emptyRead (r.head.v.runtimeCacheNotes src)
  let present ← fact (r.rows.all DynamicRows.retained = false) "no path row"
  let code ← fact (Licensed src (r.words src) (r.frame src)) "typed word support"
  let reloc ← fact ((relocationResources hread).isOk = true) "relocation support"
  let model ← fact ((validationModel src r).isOk = true) "validation model"
  let records ← fact (Licensed src (r.words src) (recordFrame pe.elf.header)) "record support"
  let readers ← fact ((pathProgramReads src pe.elf).isEmpty = true) "program reads"
  let some tr := StopTrailer.available? src pe.elf (FileTrailer.split src pe.elf) (r.words src)
    | throw "trailer resources"
  return ⟨pe,r,⟨hparse,hread,prior.down,native.down,notX86.down,notMips.down,names,kind.down,
    named.down,runpath.down,rpath.down,noOwner.down,notes.down,present.down,code.down,reloc.down,
    model.down,records.down,Array.empty_of_isEmpty readers.down,tr.down⟩⟩
end Patchelf.Research.StopQualified

def main (files : List String) : IO Unit := do
  for file in files do
    match Patchelf.Research.StopQualified.witness (← IO.FS.readBinFile file) with
    | .ok _ => IO.println s!"{file}\taccepted"
    | .error reason => IO.println s!"{file}\trefused\t{reason}"
