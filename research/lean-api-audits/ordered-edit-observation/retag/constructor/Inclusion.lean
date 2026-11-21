import Candidate
open Patchelf Patchelf.Elf Patchelf.CLI
namespace ConstructRetag

private theorem provenance (src : ByteArray) (p : ParsedElf) (h : ElfHeader) (ss : Array SectionHeader)
    (parsed : parse src = .ok p) (hd : Parse.parseHeader src = .ok h)
    (hs : Decode.decodeShdrs src h.shoff.val h.shnum.toNat = ss) : p.elf = image src h ss := by
  have read := imageRead src h ss hd hs
  simp only [parse,read,bind,Except.bind] at parsed
  split at parsed
  · cases parsed; rfl
  · repeat' split at parsed
    all_goals cases parsed

private theorem shortSome (src text : ByteArray) (e : ElfFile) (r : DynEntry) (pos base : Nat)
    (h : e.verneedIdx = none ∨ ∀ v, Adapter.ofElfFile e = .ok v →
      exclusiveSlotAt? src e v r none (some text) = none ∨ ∃ lo,
      exclusiveSlotAt? src e v r none (some text) = some ((lo,lo+text.size),none) ∧ Stored src text pos (base+lo)) :
    ∃ w, shortRoute src text e r pos base = some w := by
  unfold shortRoute
  split
  · exact ⟨_,rfl⟩
  · rename_i ne
    cases hv : Adapter.ofElfFile e with
    | error _ => exact ⟨_,rfl⟩
    | ok v =>
      simp only [pure,bind,Option.bind]
      rcases (h.resolve_left ne) v hv with hn | ⟨lo,hs,hp⟩
      · split <;> first | exact ⟨_,rfl⟩ | contradiction | simp_all
      · rcases hp with ⟨bound,apart,bytes,z⟩
        have good : ∀ k : Fin text.size, src[base+lo+k.val]? = text[k.val]? := fun k => bytes k k.isLt
        split
        · exact ⟨_,rfl⟩
        · rename_i a b eq
          have same := Option.some.inj (eq.symm.trans hs)
          cases same
          rw [show check (lo+text.size=lo+text.size ∧ _) = some ⟨⟨rfl,bound,apart,good,z⟩⟩ by exact dif_pos _]
          exact ⟨_,rfl⟩
        · grind

private theorem okAt {x : Except ε α} (h : x = .ok a) : ok x = some ⟨a,h⟩ := by cases h; rfl
private theorem atOption {x : Option α} (h : x = some a) : x.attach = some ⟨a,h⟩ := by cases h; rfl
private theorem yes {p : Prop} [Decidable p] (h : p) : check p = some ⟨h⟩ := dif_pos h

set_option maxHeartbeats 1500000 in
theorem oldIncluded (src text : ByteArray) (parsed : ParsedElf) (parsedSrc : parse src = .ok parsed)
    (rows : Array DynEntry) (pool : StringTable) (dyn strings : Section)
    (i : Nat) (other : Option Nat) (row : DynEntry)
    (ready : requirePathPool src parsed.elf = .ok ())
    (defs : parsed.elf.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF) = false)
    (table : parsed.elf.dynamic = some rows) (many : (rows.filter (·.isRpathish)).size > 1)
    (names : parsed.elf.dynstr = some pool)
    (selected : ShrinkPath.occurrences rows.zipIdx (fun r => r.1.tag.encodeU64.toNat) Prod.snd false =
      (some i,other))
    (cell : rows[i]? = some row) (tag : row.tag = .runpath)
    (old : pool.lookup row.value.toNat = some text)
    (dynAt : parsed.elf.dynamicIdx.bind (parsed.elf.sections[·]?) = some dyn)
    (poolAt : parsed.elf.dynstrIdx.bind (parsed.elf.sections[·]?) = some strings)
    (short : parsed.elf.verneedIdx = none ∨
      ∀ v, Adapter.ofElfFile parsed.elf = .ok v →
          exclusiveSlotAt? src parsed.elf v row none (some text) = none ∨
          ∃ lo, exclusiveSlotAt? src parsed.elf v row none (some text) =
            some ((lo,lo+text.size),none) ∧
            Stored src text (dyn.offset.val+i*16) (strings.offset.val+lo))
    (h : ElfHeader) (ss : Array SectionHeader)
    (hd : Parse.parseHeader src = .ok h) (hs : Decode.decodeShdrs src h.shoff.val h.shnum.toNat = ss)
    (di pi n : Nat) (tab shnames rawPool : SectionHeader)
    (whereDyn : ss.findIdx? (fun r => decide (r.type = Layout.ShType.SHT_DYNAMIC)) = some di)
    (atDyn : ss[di]? = some tab) (ty : tab.type = Layout.ShType.SHT_DYNAMIC)
    (atNames : ss[h.shstrndx.toNat]? = some shnames) (nt : shnames.type = Layout.ShType.SHT_STRTAB)
    (wherePool : ss.findIdx? (fun s =>
      match (Decode.decodeStringTable src shnames.offset.val shnames.size.val).lookup s.name.toNat with
      | some b => decide (b = ".dynstr".toUTF8) | none => false) = some pi)
    (atPool : ss[pi]? = some rawPool) (pt : rawPool.type = Layout.ShType.SHT_STRTAB)
    (sameBase : dyn.offset.val = tab.offset.val)
    (hi : i<n) (room : n<tab.size.val/16) (fit : tab.offset.val+n*16+16 ≤ src.size)
    (live : ∀ j, j<n → (atRow src tab.offset.val j).tag ≠ .null)
    (stop : (atRow src tab.offset.val n).tag = .null)
    (header : Away src (tab.offset.val+i*16) 0 64)
    (headers : ∀ j : Fin h.shnum.toNat, Away src (tab.offset.val+i*16) (h.shoff.val+j.val*64) 64)
    (nameArea : Away src (tab.offset.val+i*16) shnames.offset.val shnames.size.val)
    (poolArea : Away src (tab.offset.val+i*16) rawPool.offset.val rawPool.size.val) :
    ∃ plan, source src text = some plan ∧
      realize src text = some ⟨Encoder.splice src plan.val (Writer.writeU64 15),plan.property⟩ := by
  suffices success : ∃ plan, source src text = some plan by
    obtain ⟨plan,acquired⟩ := success
    exact ⟨plan,acquired,realizes acquired⟩
  have im := provenance src parsed h ss parsedSrc hd hs
  have diEq : parsed.elf.dynamicIdx = some di := im ▸ (tableIndex src h ss).trans whereDyn
  have namesRead := owner src h ss shnames atNames nt
  have piEq : parsed.elf.dynstrIdx = some pi := im ▸ (namedIndex src h ss _ namesRead).trans wherePool
  have dynCell : parsed.elf.sections[di]? = some dyn := by simpa only [diEq,Option.bind_some] using dynAt
  have poolCell : parsed.elf.sections[pi]? = some strings := by simpa only [piEq,Option.bind_some] using poolAt
  have d := cellAt src h ss atDyn
  have p := cellAt src h ss atPool
  rw [←im] at d p
  have eqD := Option.some.inj (dynCell.symm.trans d)
  have eqP := Option.some.inj (poolCell.symm.trans p)
  subst dyn
  subst strings
  have liveRead := dynamicAt src h ss (i:=di) (im ▸ diEq) atDyn ty
  rw [←im] at liveRead
  have sourceRows := (origRows src tab.offset.val n _ room live stop).symm.trans (Option.some.inj (liveRead.symm.trans table))
  have count : rows.size-1 = n := by rw [←sourceRows]; simp
  obtain ⟨route,shortOK⟩ := shortSome src text parsed.elf row _ _ short
  have allLive : ∀ j : Fin n, (atRow src tab.offset.val j).tag ≠ .null := fun j => live j j.isLt
  subst ss
  subst n
  obtain ⟨elf,valid⟩ := parsed
  change elf = _ at im
  subst elf
  have idx := congrArg Prod.fst selected
  let want := And.intro tag old
  let kinds := And.intro ty (And.intro nt pt)
  let limits := And.intro hi (And.intro room fit)
  let bounds := And.intro header (And.intro headers (And.intro nameArea poolArea))
  simp only [source, bind, Option.bind, okAt hd, yes valid, atOption table, atOption names, yes many,
    atOption idx, atOption cell, yes want, atOption diEq, atOption piEq, okAt ready, yes defs,
    atOption atDyn,atOption atNames,atOption atPool,yes kinds,yes limits,yes (And.intro allLive stop),
    yes bounds,shortOK]
  exact ⟨_,rfl⟩

end ConstructRetag
