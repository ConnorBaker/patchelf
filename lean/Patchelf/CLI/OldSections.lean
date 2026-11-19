module

public import Patchelf.CLI

public section

namespace Patchelf.CLI.OldSections

open Patchelf.Elf

/-- Half-open old file intervals still visible after the most recent writer. -/
abbrev History := List (Nat × Nat)

inductive Edit where
  | other | path | rename | replaceNeeded | clearVersion
  deriving BEq

private def subtract (s hole : Nat × Nat) : History :=
  if s.2 ≤ hole.1 || hole.2 ≤ s.1 then [s]
  else [(s.1, min hole.1 s.2), (max hole.2 s.1, s.2)].filter fun (lo, hi) => lo < hi

private def surviving (s : Nat × Nat) (occupied : History) : History :=
  occupied.foldl (fun spans hole => spans.flatMap (subtract · hole)) [s]

private def fileSection (s : SectionHeader) : Bool :=
  s.type != Layout.ShType.SHT_NULL && s.type != Layout.ShType.SHT_NOBITS && s.size.val > 0

private def active (e : ElfFile) (sh : Array SectionHeader) : History :=
  let h := e.header
  let headers := [(0, h.ehsize.toNat),
    (h.phoff.val, h.phoff.val + h.phnum.toNat * h.phentsize.toNat),
    (h.shoff.val, h.shoff.val + h.shnum.toNat * h.shentsize.toNat)]
  let sections := (sh.toList.filter fileSection).map fun s => (s.offset.val, s.offset.val + s.size.val)
  -- LOAD maps the byte, and GNU_RELRO protects it. Neither reads a payload
  -- of its own. INTERP, NOTE, TLS and other file-backed roles take priority.
  let segments := e.phdrs.toList.filterMap fun p =>
    if [Layout.PhType.PT_NULL, .PT_LOAD, .PT_GNU_RELRO, .PT_GNU_STACK].contains p.type || p.filesz.val == 0
    then none else some (p.offset.val, p.offset.val + p.filesz.val)
  headers ++ sections ++ segments

private def sameRole (src dst : ElfFile) (a b : SectionHeader) : Bool :=
  a.type == b.type && ((src.shstrtab.bind (·.lookup a.name.toNat)).any fun name =>
    dst.shstrtab.bind (·.lookup b.name.toNat) == some name)

private def detail (s : String) : CliError := Run.badPrecondition "no-clobber-old-sections" s

/-- An existing path/SONAME/NEEDED pointer can be changed in place before
    section placement. Layout-derived addresses still denote the old layout at
    this stage. Newly inserted dynamic rows were constructed in a separate copy. -/
private def oldDynamic (raw : ByteArray) (src dst : ElfFile) : Except CliError ByteArray := do
  let some a := src.dynamic | throw (detail "missing source DYNAMIC")
  let some b := dst.dynamic | throw (detail "missing target DYNAMIC")
  if b.size > a.size then return raw
  if b.size != a.size then throw (detail "cannot reconstruct a compacted retired DYNAMIC")
  let mut out := raw
  for h : i in [:a.size] do
    let x := a[i]
    let some y := b[i]? | throw (detail "missing target row")
    if x.tag == .null then break
    if x.isRpathish && y.isRpathish || x.tag == y.tag && [.needed, .soname, .flags1].contains x.tag then
      if x.tag != y.tag || x.value != y.value then
        out := Encoder.splice out (i * 16) (Writer.writeU64 y.tag.encodeU64 ++ Writer.writeU64 y.value)
    else if x.tag != y.tag then throw (detail "retired DYNAMIC row order changed")
  return out

/-- Recover only live retired payloads from the preceding stage. Active writes
    take precedence at every overlap, even if a future operation retires them.
    The path writer's prefix includes its old-reference scrubbing decisions. -/
def retain (history : History) (edit : Edit) (old new : ByteArray)
    (src dst : ElfFile) : Except CliError (ByteArray × History) := do
  let sh := fun (bytes : ByteArray) (e : ElfFile) =>
    Decode.decodeShdrs bytes e.header.shoff.val e.header.shnum.toNat
  let before := sh old src
  let after := sh new dst
  let mut occupied := active dst after
  let mut copies : List ((Nat × Nat) × Option ByteArray) := history.map (·, none)
  for h : i in [:before.size] do
    let s := before[i]
    if !fileSection s then continue
    let span := (s.offset.val, s.offset.val + s.size.val)
    let matchAt := after[i]?.filter (sameRole src dst s)
    let t? ← match matchAt with
      | some t => pure (some t)
      | none =>
        match after.toList.filter (sameRole src dst s) with
        | [] => pure none
        | [t] => pure (some t)
        | _ => throw (detail "ambiguous retired section")
    let some t := t? | occupied := span :: occupied; continue
    if s.offset == t.offset then continue
    if span.2 > old.size then throw (detail "retired section outside input")
    let name := src.shstrtab.bind (·.lookup s.name.toNat)
    let mut replacement : Option ByteArray := none
    if edit == .path && name == some ".dynstr".toUTF8 then
      if t.size.val < s.size.val then throw (detail "path writer shortened the source string pool")
      replacement := some (new.extract t.offset.val (t.offset.val + s.size.val))
    else if name == some ".dynamic".toUTF8 then
      replacement := some (← oldDynamic (old.extract span.1 span.2) src dst)
    else
      let inplace :=
        match edit with
        | .rename =>
          [Layout.ShType.SHT_DYNSYM, .SHT_HASH, .SHT_GNU_HASH, .SHT_GNU_VERSYM,
           .SHT_REL, .SHT_RELA].contains s.type
        | .replaceNeeded => s.type == Layout.ShType.SHT_GNU_VERNEED
        | .clearVersion => s.type == Layout.ShType.SHT_GNU_VERSYM
        | _ => false
      if inplace then
        if t.size != s.size then throw (detail "retired table changed size during in-place edit")
        replacement := some (new.extract t.offset.val (t.offset.val + t.size.val))
    copies := (span, replacement) :: copies
  let mut out := new
  let mut kept := []
  for ((start, stop), replacement) in copies do
    for (lo, hi) in surviving (start, stop) occupied do
      if lo > out.size then out := out ++ ⟨Array.replicate (lo - out.size) 0⟩
      if let some payload := replacement then
        out := payload.copySlice (lo - start) out lo (hi - lo)
      else
        out := old.copySlice lo out lo (hi - lo)
      kept := (lo, hi) :: kept
  return (out, kept)

end Patchelf.CLI.OldSections
