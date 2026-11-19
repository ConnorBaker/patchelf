import MaterialAdmission


open Patchelf Elf ClassView Research.SourceStage MaterialAdmission

def main (args : List String) : IO Unit := do
  let [file,text] := args | throw (IO.userError "INPUT TEXT")
  let src ← IO.FS.readBinFile file
  let ⟨a,w⟩ ← IO.ofExcept (readMaterials src text)
  have _ := w.realizes
  let p := a.placement src text.toUTF8 29
  IO.println s!"source Materials: old={w.old.size} refs={a.refs.size} poolSection={p.ds} off={p.off} va={p.addr} poolBytes={p.poolSize} PT_DYNAMIC={w.di} poolLOAD={w.po} dynamicLOAD={w.dynOwner}"
