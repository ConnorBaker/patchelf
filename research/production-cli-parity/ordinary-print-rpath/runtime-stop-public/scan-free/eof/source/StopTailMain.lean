import StopQualifiedMain
import StopTail
import StopTailEq

namespace Patchelf.Research.StopTailMain
open Elf CLI ClassView StoredNeeded RuntimePathStop

private def checked (p : Prop) [Decidable p] (why : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error why

private def original (src : ByteArray) : Except String {pe // parse src = .ok pe} :=
  match parse src with
  | .ok pe => .ok ⟨pe,rfl⟩
  | .error why => .error (reprStr why)

structure Witness (src : ByteArray) where
  body : ByteArray
  pe : ParsedElf
  fullRead : Read
  bodyRead : Read
  evidence : StopTail.Source src body pe fullRead bodyRead

def witness (src : ByteArray) : Except String (Witness src) := do
  let ⟨pe,parsed⟩ ← original src
  let parts := FileTrailer.split src pe.elf
  let body := parts.body
  let ⟨pb,rb,base⟩ ← StopQualified.witness body
  let same ← checked (pe = pb) "prefix parsed ELF"
  let prefixRead ← checked (body = src.extract 0 body.size) "original prefix"
  let fits ← checked (body.size ≤ src.size) "prefix extent"
  let prior ← checked ((StoredRunpath.read src).isOk = false) "preferred reader succeeded"
  let native ← checked ((src[4]? == some 1 || src[5]? == some 2) = false) "foreign ELF"
  let notX86 ← checked ((src[18]? == some 62) = false) "x86 machine"
  let notMips ← checked (linuxMips32 src = false) "MIPS machine"
  let ⟨rr,reading⟩ ← marked (read src)
  let live ← checked (rr.rows.all DynamicRows.retained = false) "no path row"
  let words ← checked (rr.words src = rb.words body) "full and prefix word assignments"
  let code ← checked (Licensed src (rr.words src) (rr.frame src)) "full word support"
  let model ← checked ((validationModel src rr).isOk = true) "full validation model"
  let owner ← checked (FileTrailer.ownership body pe.elf = FileTrailer.ownership src pe.elf) "file ownership"
  let holes ← checked (StopTrailer.active src parts = StopTrailer.active body (FileTrailer.split body pe.elf)) "active holes"
  return ⟨body,pe,rr,rb,⟨parsed,same.down.symm ▸ base,rfl,prefixRead.down,fits.down,prior.down,
    native.down,notX86.down,notMips.down,reading,live.down,words.down,code.down,model.down,owner.down,holes.down⟩⟩

def run (files : List String) : IO Unit := do
  for file in files do
    let src ← IO.FS.readBinFile file
    match witness src with
    | .ok x => IO.println s!"{file}\taccepted\t{x.body.size}\t{src.size - x.body.size}"
    | .error why => IO.println s!"{file}\trefused\t{why}"

end Patchelf.Research.StopTailMain
