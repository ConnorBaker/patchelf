import Patchelf.Elf.StoredNeeded
open Patchelf.Elf Patchelf.Elf.ClassView
namespace Patchelf.Elf.ClassView
def oldView (bs : ByteArray) : Except String View := do
  unless bs.extract 0 4 == Layout.magic && bs[6]? == some 1 do throw "invalid ELF identification"
  let some cls := bs[4]? | throw "missing EI_CLASS"
  let some order := bs[5]? | throw "missing EI_DATA"
  unless (cls == 1 || cls == 2) && (order == 1 || order == 2) do throw "unsupported ELF encoding"
  let f := Format.mk (cls == 2) (order == 2)
  let header := f.header.size
  unless header ≤ bs.size do throw "truncated ELF header"
  let read := f.field bs f.header 0
  let obj := read .kind
  unless (obj == 2 || obj == 3) && read .version == 1 do throw "wrong ELF type or version"
  let po := read .phoff
  let so := read .shoff
  let ps := read .phentsize
  let pn := read .phnum
  let ss := read .shentsize
  let sn := read .shnum
  let names := read .shstrndx
  unless read .ehsize == header && ps == f.program.size && ss == f.sectionTable.size && names < sn &&
      po + pn*ps ≤ bs.size && so + sn*ss ≤ bs.size do throw "invalid ELF header table bounds"
  let mut segments := #[]
  for i in [:pn] do
    let base := po + i*ps
    let p := f.field bs f.program base
    let flags := f.program.locate .flags base
    segments := segments.push ⟨p .kind, ⟨p .offset,p .fileSize⟩,
      p .flags, flags.pos + f.digit flags.len 0⟩
  let mut sections := #[]
  for i in [:sn] do
    let s := f.field bs f.sectionTable (so+i*ss)
    let file := Span.mk (s .offset) (s .fileSize)
    let kind := s .kind
    unless kind == 8 || file.within bs.size do throw "section outside file"
    sections := sections.push ⟨s .name,kind,file,s .address,s .link⟩
  return ⟨f,obj,names,⟨0,header⟩,⟨po,pn*ps⟩,⟨so,sn*ss⟩,sections,segments⟩
def View.oldBacking (v : View) (bs : ByteArray) (va size : Nat) : Except String Span := do
  let mut origins := #[]
  for i in [:v.segments.size] do
    let p := v.format.field bs v.format.program (v.phBase i)
    if p .kind != 1 then continue
    let covered := va ≥ p .address && va+size ≤ p .address+min (p .fileSize) (p .memorySize)
    if (Span.mk va size).overlaps ⟨p .address,p .memorySize⟩ then
      need covered "partial or zero-fill LOAD backing"
    if covered then
      let file : Span := ⟨p .offset+va-p .address,size⟩
      need (file.within bs.size) "LOAD file backing ends outside the file"
      origins := origins.push file
  let #[origin] := origins | throw "ambiguous or missing LOAD backing"
  return origin
theorem preserves_view (b : ByteArray) : oldView b = view b := rfl
theorem preserves_backing (v : View) (b : ByteArray) (va n : Nat) :
    v.oldBacking b va n = v.backing b va n := rfl
end Patchelf.Elf.ClassView
namespace Patchelf.Elf.StoredNeeded
def denseSelect (size : Nat) : Q ((Format × List Site) × Option Span) := do
  let hdr ← fetch ⟨0,64⟩
  guardQ (hdr[4]? == some 2 && hdr[5]? == some 1 && hdr.size == 64) "expected ELF64 LE"
  let f : Format := ⟨true,false⟩
  let h := f.field hdr f.header 0
  let ranges : List Span := [⟨h .phoff,h .phnum*h .phentsize⟩,⟨h .shoff,h .shnum*h .shentsize⟩]
  let mut metadata := hdr.copySlice 0 (ByteArray.mk (Array.replicate size 0)) 0 hdr.size
  for r in ranges do
    guardQ (r.within size) "invalid header table extent"
    let raw ← fetch r
    metadata := raw.copySlice 0 metadata r.pos raw.size
  let v ← liftE (view metadata)
  let di ← liftE (uniqueIndex v.segments (·.kind == 2) "PT_DYNAMIC")
  let ph := f.field metadata f.program (v.phBase di)
  let backing := fun va n => liftE (v.backing metadata va n)
  let dyn ← backing (ph .address) (ph .fileSize)
  guardQ (dyn.pos == ph .offset && dyn.len%f.dynamic.size == 0) "invalid PT_DYNAMIC file backing"
  let rows ← dynamicRows f dyn.pos (dyn.len/f.dynamic.size)
  let active := (rows.length+1)*f.dynamic.size
  let owns := fun (s : ClassView.Section) => s.kind == 6 && s.addr == ph .address && s.file.pos == dyn.pos
  let exact := fun s => owns s && s.file.len == dyn.len
  -- Keep the former election when present; otherwise require a single matching live prefix.
  let sameExtent := v.sections.any exact
  let si ← liftE (uniqueIndex v.sections (fun s => if sameExtent then exact s else owns s && active ≤ s.file.len)
    "SHT_DYNAMIC active prefix")
  let some sh := v.sections[si]? | fail "missing selected SHT_DYNAMIC"
  guardQ (active ≤ dyn.len && active ≤ sh.file.len) "DYNAMIC active prefix exceeds declaration"
  let linked := fun (i : Nat) => do
    let some sec := v.sections[i]? | fail "missing owner"
    let some pool := v.sections[sec.link]? | fail "missing linked pool"
    guardQ (pool.kind == 3 && pool.file.within size) "invalid linked string table"
    return (⟨← fetch pool.file⟩ : StringTable)
  let ds ← linked si
  let coord : Nat → Q Nat := fun tag => do
    let [(_,s)] := rows.filter (fun r => r.1 == tag) | fail "missing or duplicate DYNAMIC coordinate"
    scalar f s
  let rt : StringTable := ⟨← fetch (← backing (← coord 5) (← coord 10))⟩
  let needed := rows.filterMap fun (t,s) => if t == 1 then some (⟨false,s,rt,ds⟩ : Site) else none
  if rows.any (fun r => r.1 == 0x6fffffff || r.1 == 0x6ffffffe) then
    let va ← coord 0x6ffffffe
    let count ← coord 0x6fffffff
    let vi ← liftE (uniqueIndex v.sections (fun s => s.kind == 0x6ffffffe && s.addr == va) "runtime-associated VERNEED")
    let some ver := v.sections[vi]? | fail "missing version table"
    guardQ (ver.file == (← backing va ver.file.len) && count > 0 && count ≤ ver.file.len/16 &&
      count == f.field metadata f.sectionTable (v.shBase vi) .info) "inconsistent version need extent"
    let vs ← linked vi
    let files ← versions f ver.file ver.file.pos count
    return ((f,needed ++ files.map (fun s => ⟨true,s,rt,vs⟩)),some ver.file)
  return ((f,needed),none)


def sameSelection (b : ByteArray) : Bool :=
  match (denseSelect b.size).run b, (select b.size).run b with
  | .error a, .error c => a == c
  | .ok (((f,x),v),ss), .ok (((g,y),w),ts) =>
    let describe := fun (s : Site) => (s.version,s.word,s.runtime.bytes,s.linked.bytes)
    f == g && x.map describe == y.map describe && v == w && ss == ts
  | _,_ => false

def report (select : Nat → Q ((Format × List Site) × Option Span)) (b : ByteArray) : String := Id.run do
  match (select b.size).run b with
  | .error e => return s!"error: {e}"
  | .ok (((f,sites),ver),ss) =>
    return reprStr (f,sites.map (fun s => (s.version,s.word,hash s.runtime.bytes,hash s.linked.bytes)),ver,ss)
end Patchelf.Elf.StoredNeeded

def main (args : List String) : IO Unit := do
  let [mode,path] := args | throw <| IO.userError "mode and file required"
  let b ← IO.FS.readBinFile path
  if mode == "compare" then
    unless StoredNeeded.sameSelection b do throw <| IO.userError "complete selections or trace differ"
    return
  let q := if mode == "dense" then StoredNeeded.denseSelect else StoredNeeded.select
  IO.println (StoredNeeded.report q b)
