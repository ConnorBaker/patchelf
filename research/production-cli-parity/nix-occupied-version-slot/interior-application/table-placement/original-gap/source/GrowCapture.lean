import GrowRows
open Patchelf.Elf Patchelf.CLI
namespace GrowRows

private def okValue (value : Except ε α) (why : String) : Except String {x // value = .ok x} :=
  match value with
  | .ok x => .ok ⟨x,rfl⟩
  | .error _ => .error why

private def someValue (value : Option α) (why : String) : Except String {x // value = some x} :=
  match value with
  | some x => .ok ⟨x,rfl⟩
  | none => .error why

private def single (rows : Array DynEntry) : Except String {x // rows = #[x]} :=
  match rows with
  | #[x] => .ok ⟨x,rfl⟩
  | _ => .error "expected one path row"

private def needP (p : Prop) [Decidable p] (why : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error why

def capture (src : ByteArray) (e : ElfFile) (path : ByteArray) : Except String (Source src e path) := do
  let ⟨v,adapted⟩ ← okValue (Adapter.ofElfFile e) "untyped original ELF"
  let ⟨dynamic⟩ ← needP (v.dynamic.isSome = true) "absent DYNAMIC"
  let ⟨normal⟩ ← needP ((e.dynstr.any (·.bytes.isEmpty) ||
    (e.dynamic.getD #[]).any (fun r => r.tag == .strsz && r.value == 0)) = false) "empty path pool"
  let ⟨(),pool⟩ ← okValue (requirePathPool src e) "original pool mismatch"
  let ⟨defs⟩ ← needP (e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF) = false) "VERDEF present"
  let ⟨row,hp⟩ ← single (pathRows e)
  let ⟨old,spelling⟩ ← someValue (e.dynstr.bind (·.lookup row.value.toNat)) "missing original path string"
  let ⟨grow⟩ ← needP (old.size < path.size) "request fits the old string"
  let ⟨room⟩ ← needP (((selected src e v row path).bind Prod.snd).all (fun s => s.stop < path.size) = true) "request fits an elected slot"
  let ⟨i,idx⟩ ← someValue e.dynamicIdx "missing original DYNAMIC index"
  let ⟨area,areaRead⟩ ← someValue e.sections[i]? "missing original DYNAMIC area"
  let ⟨clear⟩ ← needP ((sourceReads src e i area).isEmpty = true) "retained reader of DYNAMIC size"
  return ⟨v,row,old,i,area,adapted,dynamic,normal,pool,defs,hp,spelling,grow,room,idx,areaRead,List.isEmpty_iff.mp clear⟩
structure Original (src path : ByteArray) where
  parsed : ParsedElf
  read : parse src = .ok parsed
  resources : Source src parsed.elf path

def captureOriginal (src path : ByteArray) : Except String (Original src path) := do
  let ⟨parsed,read⟩ ← okValue (parse src) "invalid original ELF"
  return ⟨parsed,read,← capture src parsed.elf path⟩
end GrowRows
#print axioms GrowRows.capture
