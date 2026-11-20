import Canonical
open Patchelf.Elf FirstStage
def main (files : List String) : IO Unit := do
  for file in files do
    let source ← IO.FS.readBinFile file
    let .ok pe := parse source | throw <| IO.userError "source parser"
    let some rows := pe.elf.dynamic | throw <| IO.userError "DYNAMIC absent"
    let some last := rows.back? | throw <| IO.userError "empty rows"
    let supported := rows.pop.all fun d => passive d.tag
    let single := pe.elf.dynsym.any fun syms => syms.size == 1 && syms[0]?.any (·.st_name == 0)
    let .ok v := Adapter.ofElfFile pe.elf | throw <| IO.userError "adapter"
    if h : v.dynamic.isSome then
      let path : ByteArray := ⟨#[47,255]⟩
      let ed := replacePathBytes source pe.elf v true path h none
      let ds := ed.dynstr.toTable.lookup 1 == some path
      let action := ed.dynamic.any fun d =>
        let out := Adapter.patchDynamicEntries rows d
        out.toList.map (fun x => (x.tag,x.value)) ==
          ((rows.pop.push ⟨.rpath,1⟩).push last).toList.map (fun x => (x.tag,x.value))
      IO.println s!"{file} prefix={supported} terminal={last.tag == .null} onlyNoName={single} size={v.dynstr.size} rawFFRead={ds} rowAction={action}"
