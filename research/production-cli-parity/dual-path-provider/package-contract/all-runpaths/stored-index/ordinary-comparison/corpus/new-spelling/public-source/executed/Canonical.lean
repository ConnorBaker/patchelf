import Patchelf.CLI.PathRows
open Patchelf Patchelf.Elf Patchelf.CLI
namespace CanonicalFitting

theorem result (opts : Options) (src data : ByteArray) (e : ElfFile)
    (v : ValidElfFile) (rows : Array DynEntry) (pool : StringTable)
    (i : Nat) (other : Option Nat) (row : DynEntry) (old : ByteArray)
    (dyn strings : Elf.Section) (lo hi : Nat)
    (hpool : requirePathPool src e = .ok ())
    (hdefs : e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF) = false)
    (hrows : e.dynamic = some rows) (hstr : e.dynstr = some pool)
    (hocc : ShrinkPath.occurrences rows.zipIdx (fun r => r.1.tag.encodeU64.toNat)
      Prod.snd (!opts.forceRpath) = (some i,other))
    (hrow : rows[i]? = some row) (hold : pool.lookup row.value.toNat = some old)
    (hdiff : (old == data) = false)
    (hdyn : e.dynamicIdx.bind (e.sections[·]?) = some dyn)
    (hstrings : e.dynstrIdx.bind (e.sections[·]?) = some strings)
    (hadapt : Adapter.ofElfFile e = .ok v)
    (hselected : exclusiveSlotAt? src e v row none (some data) = some ((lo,hi),none))
    (hfit : data.size ≤ hi-lo) :
    replaceMultiplePathsBytes opts src e data = .ok (.bytes
      (rewritePathRange (if row.tag == (if opts.forceRpath then .rpath else .runpath) then src else
        Encoder.splice src (dyn.offset.val+i*Layout.dynEntrySize)
          (Writer.writeU64 (if opts.forceRpath then DynTag.rpath else .runpath).encodeU64))
        (strings.offset.val+lo) (strings.offset.val+hi) data)) := by
  simp [replaceMultiplePathsBytes, hpool, withVersionPath, hdefs, hrows, hstr,
    hocc, hrow, hold, hdiff, hdyn, hstrings, hadapt, hselected, hfit,
    Except.mapError, Except.bind, Bind.bind, Pure.pure, Except.pure]

private def okAt (label : String) (x : Except ε α) : Except String {a // x = .ok a} :=
  match x with | .error _ => .error label | .ok a => .ok ⟨a,rfl⟩
private def someAt (label : String) (x : Option α) : Except String {a // x = some a} :=
  match x with | none => .error label | some a => .ok ⟨a,rfl⟩

/-- Every acquisition/check consumes the original bytes, model or request. -/
def fromOriginal (opts : Options) (src data : ByteArray) (e : ElfFile) :
    Except String {out // replaceMultiplePathsBytes opts src e data = .ok (.bytes out)} := do
  let ⟨(),hp⟩ ← okAt "path pool" (requirePathPool src e)
  if hd : e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF) = false then
    let ⟨rows,hr⟩ ← someAt "DYNAMIC" e.dynamic
    let ⟨pool,hs⟩ ← someAt "STRTAB" e.dynstr
    match hc : ShrinkPath.occurrences rows.zipIdx (fun r => r.1.tag.encodeU64.toNat)
        Prod.snd (!opts.forceRpath) with
    | (none,_) => throw "path occurrence"
    | (some i,other) =>
      let ⟨row,he⟩ ← someAt "row" rows[i]?
      let ⟨old,ho⟩ ← someAt "old spelling" (pool.lookup row.value.toNat)
      if hf : (old == data) = false then
        let ⟨dyn,hdy⟩ ← someAt "dynamic section" (e.dynamicIdx.bind (e.sections[·]?))
        let ⟨strings,hst⟩ ← someAt "string section" (e.dynstrIdx.bind (e.sections[·]?))
        let ⟨v,hv⟩ ← okAt "adapter" (Adapter.ofElfFile e)
        match hsel : exclusiveSlotAt? src e v row none (some data) with
        | some ((lo,hi),none) =>
          if fit : data.size ≤ hi-lo then
            return ⟨_,result opts src data e v rows pool i other row old dyn strings lo hi
              hp hd hr hs hc he ho hf hdy hst hv hsel fit⟩
          else throw "not fitting"
        | _ => throw "not canonical exclusive slot"
      else throw "unchanged spelling"
  else throw "VERDEF outside source profile"

/-- Includes the actual original parser; no caller-supplied model is elected. -/
def fromBytes (opts : Options) (src data : ByteArray) :
    Except String {p : ParsedElf × ByteArray // parse src = .ok p.1 ∧
      replaceMultiplePathsBytes opts src p.1.elf data = .ok (.bytes p.2)} := do
  let ⟨pe,hp⟩ ← okAt "parse" (parse src)
  let ⟨out,ho⟩ ← fromOriginal opts src data pe.elf
  return ⟨(pe,out),hp,ho⟩

#print axioms fromBytes
#print axioms result
#print axioms fromOriginal
