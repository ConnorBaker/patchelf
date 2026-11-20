import HandlerOutput
import CheckStatic
import OriginalFree
import SourceMapped
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Adapter Patchelf.CLI
namespace FirstStage
deriving instance DecidableEq for DynEntry
deriving instance DecidableEq for Symbol
deriving instance DecidableEq for DynamicSection
deriving instance DecidableEq for StringTable

def Claimed (opts : Options) (src path : ByteArray) : Prop :=
  ∃ parsed out, parse src = .ok parsed ∧ replacePathRowsBytes opts src parsed.elf path = .ok (.bytes out) ∧
    firstPathMeaning out (some (pathCode opts.forceRpath,path)) = .ok (false,#[]) ∧
    (do let w ← view out; w.dynamicStrings out) = .ok #[(pathCode opts.forceRpath,path)]

structure Qualified (opts : Options) (src path : ByteArray) where
  parsed : ParsedElf
  original : parse src = .ok parsed
  edit : ElfFile
  ready : Direct src parsed.elf edit
  result : let out := encodeEditWith opts.pageSize parsed.elf edit (some src)
           replacePathRowsBytes opts src parsed.elf path = .ok (.bytes out) ∧
           firstPathMeaning out (some (pathCode opts.forceRpath,path)) = .ok (false,#[]) ∧
           (do let w ← view out; w.dynamicStrings out) = .ok #[(pathCode opts.forceRpath,path)]

  dyn : ClassView.Section
  sym : ClassView.Section
  hash : Nat
  poolVA : Nat
  symbolsVA : Nat
  roles : let t := syncDtStrszInFile (placed src parsed.elf edit)
          let out := encodeEditWith opts.pageSize parsed.elf edit (some src)
          ChangedRole.KindAmounts (electedView t).sections dyn sym →
          ∃ n bytes, pathNameSource out = .ok (some (ChangedRole.single (electedView t)
            (ChangedRole.roleAt dyn.file bytes (ChangedRole.newRows hash poolVA symbolsVA n (pathCode opts.forceRpath))
              #[(pathCode opts.forceRpath,some path)])))

/-- The executable decision only consumes the original bytes, requested spelling
    and the allocator's structured resources. All final reads occur in its proof. -/
def prepareCertificate (opts : Options) (src path : ByteArray) : Except String (Qualified opts src path) := do
  match hp : parse src with
  | .error _ => throw "source parser"
  | .ok parsed =>
    let e := parsed.elf
    let some rs := e.dynamic | throw "dynamic"
    let some last := rs.back? | throw "terminator"
    let some h := rs[0]? | throw "GNU hash"
    let some p := rs[1]? | throw "pool coordinate"
    let some s := rs[2]? | throw "symbol coordinate"
    let ⟨original⟩ ← requireFact "source DYNAMIC shape" (e.dynamic = some ((five h.value p.value s.value).toArray.push ⟨.null,last.value⟩))
    match hv : ofElfFile e with
    | .error _ => throw "adapter"
    | .ok v =>
      let ⟨free⟩ ← requireFact "borrow" (originalFree src e = true)
      let ⟨dyn⟩ ← requireFact "typed DYNAMIC" (v.dynamic = some (DynamicSection.empty v.dynstr))
      let ⟨small⟩ ← requireFact "pool" (v.dynstr.size = 0 ∨ v.dynstr.toTable = nulPool)
      let ⟨raw⟩ ← requireFact "empty or NUL spelling" (path.size ≠ 0 ∧ StringTable.NoNullBytes path)
      let some ix := e.dynstrIdx | throw "pool index missing"
      let ⟨index⟩ ← requireFact "pool index" (e.dynstrIdx = some ix)
      let ⟨fit⟩ ← requireFact "section index" (ix < e.sections.size)
      let ⟨kind⟩ ← requireFact "pool type" (e.sections[ix].type = Layout.ShType.SHT_STRTAB)
      let ⟨ni⟩ ← requireFact "interp" v.interp.isNone
      let ⟨sym⟩ ← requireFact "zero symbol" (observedSymbols v = some #[zeroSym])
      let ⟨first⟩ ← requireFact "first pool" ((e.dynstr.any (fun (st : StringTable) => st.bytes.isEmpty) || (e.dynamic.getD #[]).any (fun (r : DynEntry) => r.tag == DynTag.strsz && r.value == 0)) = true)
      let ⟨nd⟩ ← requireFact "version definitions" (e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF) = false)
      let ⟨srcOK⟩ ← requireFact "source meaning" (firstPathMeaning src none = Except.ok (false,(#[] : Array (Nat × Nat))))
      let has : v.dynamic.isSome := by simp [dyn]
      let edit := toElfFile e (replacePathBytes src e v opts.forceRpath path has none)
      let ⟨r,g⟩ ← static? src e edit ix 5 p.value s.value
      return ⟨parsed,hp,edit,r.direct,by
        obtain ⟨out,actual,meaning,text⟩ := sectionPublic opts src e v path h.value p.value s.value last.value
          original hv ((checkFree src e).mp free) dyn small raw.1 raw.2 ix index fit kind
          (Option.isNone_iff_eq_none.mp ni) sym first nd srcOK r g
        have noPaths : (e.dynamic.getD #[]).filter DynEntry.isRpathish = #[] := by
          rw [original]; simp [five,DynEntry.isRpathish]
        have eq := handlerOutput opts src e path first noPaths nd srcOK hv has ((checkFree _ _).mp free) out actual
        rw [←show out = encodeEditWith opts.pageSize e edit (some src) from eq]
        exact ⟨actual,meaning,text⟩,r.dyn.record,g.sym.record,h.value.toNat,p.value.toNat,s.value.toNat,
        sourceMapped opts src e v path h.value p.value s.value last.value original dyn small raw.1 raw.2 ix index fit kind
          (Option.isNone_iff_eq_none.mp ni) sym r g⟩

def certificate (opts : Options) (src path : ByteArray) : Except String (PLift (Claimed opts src path)) := do
  let q ← prepareCertificate opts src path
  return ⟨⟨q.parsed,_,q.original,q.result⟩⟩

end FirstStage
#print axioms FirstStage.certificate
