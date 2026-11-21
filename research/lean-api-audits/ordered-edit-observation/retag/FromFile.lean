import Fresh
open Patchelf Patchelf.Elf Patchelf.CLI
namespace OrderedRetag

/-- Begin with the actual parser, perform the ordinary action, then reacquire both section owners from its bytes. -/
theorem fromOriginal (src text : ByteArray) (parsed : ParsedElf) (parsedSrc : parse src = .ok parsed)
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
    let predicted := ((List.range n).map (afterRow src tab.offset.val i)).toArray.push (atRow src tab.offset.val n)
    let sourcePool := Decode.decodeStringTable src rawPool.offset.val rawPool.size.val
    ∃ out fresh,
      ((parse src).toOption.bind fun pe => (flagPathResult {forceRpath:=true}
        ⟨ProgramEditSource.ofInput src pe,none,none⟩ text).toOption) = some (.bytes out) ∧
      parseImage out = .ok fresh ∧ fresh.dynamicIdx = some di ∧ fresh.dynstrIdx = some pi ∧
      fresh.dynamic = some predicted ∧ fresh.dynstr = some sourcePool ∧
      ∀ k, Run.lastDynString fresh k =
        (predicted.findRev? (·.tag == k)).bind (fun r => sourcePool.lookup r.value.toNat) := by
  let st : FlagFileState := ⟨ProgramEditSource.ofInput src parsed,none,none⟩
  obtain ⟨out, action, emitted, _⟩ := forced {forceRpath:=true} st text rows pool dyn strings
    i other row rfl rfl ready defs table many names selected cell tag old dynAt poolAt
    n (tab.size.val/16) hi room (sameBase.symm ▸ fit) (sameBase.symm ▸ live) (sameBase.symm ▸ stop) short
  obtain ⟨f,image,dynIdx,poolIdx,rowsRead,poolRead⟩ := whole src h ss hd hs di pi i n tab shnames rawPool
    whereDyn atDyn ty atNames nt wherePool atPool pt hi room fit live stop header headers nameArea poolArea
  have eq : out = Encoder.splice src (tab.offset.val+i*16) (Writer.writeU64 15) := emitted.trans (by rw [sameBase]; rfl)
  refine ⟨out,f,?_,eq.symm ▸ image,dynIdx,poolIdx,rowsRead,poolRead,?_⟩
  · rw [parsedSrc]
    exact congrArg Except.toOption action
  · intro k
    simp only [Run.lastDynString,rowsRead,poolRead,bind,Option.bind]

end OrderedRetag
