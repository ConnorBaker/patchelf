import Active
import RewriteRange
import NativeHeaderFrame
import SectionFrame
open Patchelf Patchelf.Elf Patchelf.CLI
namespace ConstructRetag

def atRow (src : ByteArray) (base i : Nat) := Decode.decodeDynEntry src (base+i*16)

/-- Change by ordinal, including when two original occurrences have equal tag and index. -/
def afterRow (src : ByteArray) (base chosen i : Nat) : DynEntry :=
  let r := atRow src base i
  if i = chosen then {r with tag := .rpath} else r

theorem row_read (src : ByteArray) (base chosen i : Nat)
    (word : base+chosen*16+8 ≤ src.size) (row : base+i*16+16 ≤ src.size) :
    atRow (Encoder.splice src (base+chosen*16) (Writer.writeU64 15)) base i =
      afterRow src base chosen i := by
  have sz : (Writer.writeU64 15).size = 8 := by simp
  have v := Reader.readU64_splice_disjoint src (base+chosen*16) (Writer.writeU64 15)
    (by omega) (base+i*16+8) (by omega) (by by_cases h : i < chosen <;> omega)
  unfold atRow afterRow
  by_cases h : i = chosen
  · subst i
    have t := Reader.readU64_splice_at_off_inside src (base+chosen*16) (Writer.writeU64 15)
      (by omega) (base+chosen*16) (by omega) (by omega)
    simp [Decode.decodeDynEntry,atRow,t,v,readU64_writeU64]
    rfl
  · have t := Reader.readU64_splice_disjoint src (base+chosen*16) (Writer.writeU64 15)
      (by omega) (base+i*16) (by omega) (by by_cases h' : i < chosen <;> omega)
    simp [h,Decode.decodeDynEntry,atRow,t,v]

/-- The actual first-NULL decoder reopens the complete active table at its elected extent. -/
theorem reopen (src : ByteArray) (base chosen n cap : Nat) (hi : chosen < n) (room : n < cap)
    (fit : base + n*16 + 16 ≤ src.size)
    (live : ∀ j, j < n → (atRow src base j).tag ≠ .null)
    (stop : (atRow src base n).tag = .null) :
    Decode.decodeDynamic (Encoder.splice src (base+chosen*16) (Writer.writeU64 15)) base cap =
      ((List.range n).map (afterRow src base chosen)).toArray.push (atRow src base n) := by
  let rs := (List.range n).map (afterRow src base chosen)
  have len : rs.length = n := by simp [rs]
  have result := read_active (Encoder.splice src (base+chosen*16) (Writer.writeU64 15))
    base cap 0 rs (atRow src base n) stop #[] (by omega)
    (fun k => by
      have bound := k.isLt
      simpa [rs] using row_read src base chosen k.val (by omega) (by omega))
    (fun r mem => by
      obtain ⟨j,memj,rfl⟩ := List.mem_map.mp mem
      have lj := List.mem_range.mp memj
      by_cases he : j = chosen <;> simp [afterRow,he,live j lj])
    (by simpa [len,afterRow,show n ≠ chosen by omega] using
      row_read src base chosen n (by omega) (by omega))
  simpa [Decode.decodeDynamic,rs] using result

/-- Source permission for the exclusive-window branch to copy an already stored spelling. -/
def Stored (src text : ByteArray) (tag lo : Nat) : Prop :=
  lo+text.size < src.size ∧ (tag+8 ≤ lo ∨ lo+text.size < tag) ∧
  (∀ k, k < text.size → src[lo+k]? = text[k]?) ∧ src[lo+text.size]? = some 0

private theorem stays (src text : ByteArray) (tag lo : Nat)
    (word : tag+8 ≤ src.size) (old : Stored src text tag lo) :
    let out := Encoder.splice src tag (Writer.writeU64 15)
    rewritePathRange out lo (lo+text.size) text = out := by
  rcases old with ⟨bound,apart,bytes,zero⟩
  let out := Encoder.splice src tag (Writer.writeU64 15)
  have same (j : Nat) (h₁ : lo ≤ j) (h₂ : j ≤ lo+text.size) : out[j]? = src[j]? := by
    have w : (Writer.writeU64 15).size = 8 := by simp
    have a := Reader.readU8_splice_disjoint src tag (Writer.writeU64 15)
      (by omega) j (by omega) (by omega)
    have h : j < out.size := by simp [out]; omega
    simpa [Reader.readU8, getElem?_pos, h, show j < src.size by omega, out] using congrArg some a
  apply ByteArray.ext
  apply Array.ext_getElem?
  intro j
  change (rewritePathRange out lo (lo+text.size) text)[j]? = out[j]?
  rw [Research.VerdefPath.rewrite_byte _ _ _ _ _ (by omega) (by simpa [out] using bound) (by omega)]
  split
  · rename_i hj
    rw [same j (by omega) (by omega), ← hj, zero]
  · split
    · rename_i hj
      have b := bytes (j-lo) (by omega)
      rw [show lo+(j-lo) = j by omega] at b
      rw [same j (by omega) (by omega),b]
    · rfl

/-- A source window has genuine backing and lies outside the eight-byte tag write. -/
def Away (src : ByteArray) (tag a k : Nat) : Prop :=
  a+k ≤ src.size ∧ (a+k ≤ tag ∨ tag+8 ≤ a)

theorem extract_frame (src : ByteArray) (pos a k : Nat) (fits : pos+8 ≤ src.size)
    (w : Away src pos a k) : (Encoder.splice src pos (Writer.writeU64 15)).extract a (a+k) =
      src.extract a (a+k) := by
  obtain ⟨bound,separate⟩ := w
  have sz : (Writer.writeU64 15).size = 8 := by simp
  apply ByteArray.ext
  apply Array.ext (by simp [ByteArray.size_data])
  intro j hj _
  have h : j < k := by simpa [ByteArray.size_data,ByteArray.size_extract,Nat.min_eq_left bound] using hj
  change ((Encoder.splice src pos (Writer.writeU64 15)).extract a (a+k))[j] = (src.extract a (a+k))[j]
  rw [ByteArray.getElem_extract,ByteArray.getElem_extract]
  have z := Reader.readU8_splice_disjoint src pos (Writer.writeU64 15) (by omega) (a+j) (by omega) (by omega)
  simpa [Reader.readU8, show a+j < src.size by omega] using z

def image (bs : ByteArray) (h : ElfHeader) (ss : Array SectionHeader) : ElfFile :=
  ⟨h,Decode.decodePhdrs bs h.phoff.val h.phnum.toNat, sectionsFromShdrs bs ss⟩

theorem owner (src : ByteArray) (h : ElfHeader) (ss : Array SectionHeader)
    (names : SectionHeader) (atNames : ss[h.shstrndx.toNat]? = some names)
    (kind : names.type = Layout.ShType.SHT_STRTAB) :
    (image src h ss).shstrtab = some (Decode.decodeStringTable src names.offset.val names.size.val) := by
  obtain ⟨bound,atNames⟩ := getElem?_eq_some_iff.mp atNames
  simp [ElfFile.shstrtab,image,sectionsFromShdrs,bound,atNames,sectionFromShdr,decodeSectionContent,kind, show Layout.ShType.SHT_STRTAB ≠ Layout.ShType.SHT_NOBITS by decide]

theorem tableIndex (src : ByteArray) (h : ElfHeader) (ss : Array SectionHeader) :
    (image src h ss).dynamicIdx = ss.findIdx? (fun s => decide (s.type = Layout.ShType.SHT_DYNAMIC)) := by
  simp [ElfFile.dynamicIdx,ElfFile.findUniqueTypeIdx,ElfFile.firstIdxWhereIn,image,sectionsFromShdrs,Function.comp_def]

theorem namedIndex (src : ByteArray) (h : ElfHeader) (ss : Array SectionHeader) (names : StringTable)
    (ns : (image src h ss).shstrtab = some names) :
    (image src h ss).dynstrIdx = ss.findIdx? (fun s =>
      match names.lookup s.name.toNat with | some b => decide (b = ".dynstr".toUTF8) | none => false) := by
  simp only [ElfFile.dynstrIdx,ElfFile.findIdxByName,ns]
  simp [ElfFile.firstIdxWhereIn,image,sectionsFromShdrs,
    Function.comp_def,sectionFromShdr]
  rfl

theorem imageRead (src : ByteArray) (h : ElfHeader) (ss : Array SectionHeader)
    (hd : Parse.parseHeader src = .ok h) (hs : Decode.decodeShdrs src h.shoff.val h.shnum.toNat = ss) :
    parseImage src = .ok (image src h ss) := by
  unfold parseImage
  rw [hd]
  change Except.ok (ε:=ParseError) (image src h (Decode.decodeShdrs src h.shoff.val h.shnum.toNat)) = _
  rw [hs]

theorem cellAt (src : ByteArray) (h : ElfHeader) (ss : Array SectionHeader) {i : Nat} {s : SectionHeader} (hs : ss[i]? = some s) :
    (image src h ss).sections[i]? = some (sectionFromShdr src s) := by
  simpa [image,sectionsFromShdrs] using congrArg (Option.map (sectionFromShdr src)) hs

theorem dynamicAt (src : ByteArray) (h : ElfHeader) (ss : Array SectionHeader)
    (idx : (image src h ss).dynamicIdx = some i) (hs : ss[i]? = some s) (ty : s.type = Layout.ShType.SHT_DYNAMIC) :
    (image src h ss).dynamic = some (Decode.decodeDynamic src s.offset.val (s.size.val/16)) := by
  obtain ⟨bound,cell⟩ := getElem?_eq_some_iff.mp hs
  simp only [ElfFile.dynamic,ElfFile.contentAt,idx,Option.bind_some]
  simp [image,sectionsFromShdrs,bound,cell,sectionFromShdr,decodeSectionContent,ty,Layout.dynEntrySize,
    show Layout.ShType.SHT_DYNAMIC ≠ Layout.ShType.SHT_NOBITS by decide,
    show Layout.ShType.SHT_DYNAMIC ≠ Layout.ShType.SHT_STRTAB by decide]

private theorem poolAt (src : ByteArray) (h : ElfHeader) (ss : Array SectionHeader)
    (idx : (image src h ss).dynstrIdx = some i) (hs : ss[i]? = some s) (ty : s.type = Layout.ShType.SHT_STRTAB) :
    (image src h ss).dynstr = some (Decode.decodeStringTable src s.offset.val s.size.val) := by
  obtain ⟨bound,cell⟩ := getElem?_eq_some_iff.mp hs
  simp only [ElfFile.dynstr,ElfFile.contentAt,idx,Option.bind_some]
  simp [image,sectionsFromShdrs,bound,cell,sectionFromShdr,decodeSectionContent,ty,
    show Layout.ShType.SHT_STRTAB ≠ Layout.ShType.SHT_NOBITS by decide]

theorem origRows (src : ByteArray) (base n cap : Nat)
    (room : n < cap) (live : ∀ j, j<n → (atRow src base j).tag ≠ .null)
    (stop : (atRow src base n).tag = .null) :
    Decode.decodeDynamic src base cap = ((List.range n).map (atRow src base)).toArray.push (atRow src base n) := by
  let rs := (List.range n).map (atRow src base)
  have L := read_active src base cap 0 rs (atRow src base n) stop #[] (by simpa [rs] using room)
    (fun k => by simp [rs,atRow])
    (fun r hr => by obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr; exact live j (List.mem_range.mp hj))
    (by simp [rs,atRow])
  simpa [Decode.decodeDynamic,rs] using L

def ok (x : Except ε α) : Option {a // x = .ok a} :=
  match x with | .ok a => some ⟨a,rfl⟩ | .error _ => none

def check (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

/-- The source elects an ordinal. Its new tag changes independently of equal survivor spellings or indices. -/
def request (rows : Array DynEntry) (i : Nat) := rows.mapIdx fun j r =>
  if j = i then {r with tag := .rpath} else r

/-- The ordinary stage emits this byte image. Both owners and their complete payloads are reacquired. -/
def Effect (src text out : ByteArray) : Prop :=
  ∃ (pe : ParsedElf) (fresh : ElfFile) (rows : Array DynEntry) (pool : StringTable) (i di pi : Nat),
    parse src = .ok pe ∧ pe.elf.dynamic = some rows ∧ pe.elf.dynstr = some pool ∧
    (ShrinkPath.occurrences rows.zipIdx (fun r => r.1.tag.encodeU64.toNat) Prod.snd).1 = some i ∧
    (∃ row, rows[i]? = some row ∧ row.tag = .runpath ∧ pool.lookup row.value.toNat = some text) ∧
    pe.elf.dynamicIdx = some di ∧ pe.elf.dynstrIdx = some pi ∧
    flagPathResult {forceRpath:=true} ⟨ProgramEditSource.ofInput src pe,none,none⟩ text = .ok (.bytes out) ∧
    parseImage out = .ok fresh ∧ fresh.dynamicIdx = some di ∧ fresh.dynstrIdx = some pi ∧
    fresh.dynamic = some (request rows i) ∧ fresh.dynstr = some pool ∧
    ∀ k, Run.lastDynString fresh k = ((request rows i).findRev? (·.tag == k)).bind (fun r => pool.lookup r.value.toNat)

private instance : Decidable (Away src tag a k) := by unfold Away; infer_instance

def shortRoute (src text : ByteArray) (e : ElfFile) (row : DynEntry) (pos base : Nat) :
    Option (PLift (e.verneedIdx = none ∨ ∀ v, Adapter.ofElfFile e = .ok v →
      exclusiveSlotAt? src e v row none (some text) = none ∨ ∃ lo,
        exclusiveSlotAt? src e v row none (some text) = some ((lo,lo+text.size),none) ∧
        Stored src text pos (base+lo))) := do
  if h : e.verneedIdx = none then return ⟨Or.inl h⟩
  match Adapter.ofElfFile e with
  | .error _ => return ⟨Or.inr (by intro v impossible; cases impossible)⟩
  | .ok v =>
    match hs : exclusiveSlotAt? src e v row none (some text) with
    | none => return ⟨Or.inr (by intro w eq; cases eq; exact Or.inl hs)⟩
    | some ((lo,hi),none) =>
      let ⟨endAt,bound,apart,body,zero⟩ ← check (hi = lo+text.size ∧ base+lo+text.size < src.size ∧
        (pos+8 ≤ base+lo ∨ base+lo+text.size < pos) ∧ (∀ k : Fin text.size, src[base+lo+k.val]? = text[k.val]?) ∧ src[base+lo+text.size]? = some 0)
      return ⟨Or.inr (by
        intro w eq
        cases eq
        exact Or.inr ⟨lo,endAt ▸ hs,bound,apart,fun k hk => body ⟨k,hk⟩,zero⟩)⟩
    | _ => none

private theorem retagRows (src : ByteArray) (base n i : Nat) (hi : i<n) :
    ((List.range n).map (afterRow src base i)).toArray.push (atRow src base n) =
      request (((List.range n).map (atRow src base)).toArray.push (atRow src base n)) i := by
  apply Array.ext (by simp [request])
  intro j h _
  by_cases lt : j<n
  · simp [request,lt,afterRow]
  · have last : j=n := by simp at h; omega
    subst j
    simp [request,show n ≠ i by omega]

set_option maxHeartbeats 800000 in
def source (src text : ByteArray) : Option {pos // Effect src text (Encoder.splice src pos (Writer.writeU64 15))} := do
  let ⟨h,hd⟩ ← ok (Parse.parseHeader src)
  let ss := Decode.decodeShdrs src h.shoff.val h.shnum.toNat
  let e := image src h ss
  let ⟨valid⟩ ← check e.IsValid
  let parsed : ParsedElf := ⟨e,valid⟩
  have parsedSrc : parse src = .ok parsed := by
    simp only [parse,imageRead src h ss hd rfl,bind,Except.bind]
    exact dif_pos valid
  let ⟨rows,table⟩ ← Option.attach parsed.elf.dynamic
  let ⟨pool,names⟩ ← Option.attach parsed.elf.dynstr
  let ⟨many⟩ ← check ((rows.filter (·.isRpathish)).size > 1)
  let election := ShrinkPath.occurrences rows.zipIdx (fun r => r.1.tag.encodeU64.toNat) Prod.snd
  let ⟨i,selectedIdx⟩ ← Option.attach election.1
  let ⟨row,cell⟩ ← Option.attach rows[i]?
  let ⟨tag,old⟩ ← check (row.tag = .runpath ∧ pool.lookup row.value.toNat = some text)
  let ⟨di,dynamicIndex⟩ ← Option.attach parsed.elf.dynamicIdx
  let ⟨pi,poolIndex⟩ ← Option.attach parsed.elf.dynstrIdx
  let ⟨_,ready⟩ ← ok (requirePathPool src parsed.elf)
  let ⟨defs⟩ ← check (parsed.elf.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF) = false)
  let ⟨tab,atDyn⟩ ← Option.attach ss[di]?
  let ⟨shnames,atNames⟩ ← Option.attach ss[h.shstrndx.toNat]?
  let ⟨rawPool,atPool⟩ ← Option.attach ss[pi]?
  let ⟨ty,nt,pt⟩ ← check (tab.type = Layout.ShType.SHT_DYNAMIC ∧ shnames.type = Layout.ShType.SHT_STRTAB ∧
    rawPool.type = Layout.ShType.SHT_STRTAB)
  let dyn := sectionFromShdr src tab
  let strings := sectionFromShdr src rawPool
  let ds := Decode.decodeStringTable src rawPool.offset.val rawPool.size.val
  let n := rows.size-1
  let pos := tab.offset.val+i*16
  let out := Encoder.splice src pos (Writer.writeU64 DynTag.rpath.encodeU64)
  let ⟨hi,room,fit⟩ ← check (i<n ∧ n<tab.size.val/16 ∧ tab.offset.val+n*16+16 ≤ src.size)
  let ⟨live,stop⟩ ← check ((∀ j : Fin n, (atRow src tab.offset.val j).tag ≠ .null) ∧ (atRow src tab.offset.val n).tag = .null)
  let ⟨header,headers,nameArea,poolArea⟩ ← check (Away src pos 0 64 ∧
    (∀ j : Fin h.shnum.toNat, Away src pos (h.shoff.val+j.val*64) 64) ∧
    Away src pos shnames.offset.val shnames.size.val ∧ Away src pos rawPool.offset.val rawPool.size.val)
  let ⟨short⟩ ← shortRoute src text parsed.elf row (dyn.offset.val+i*16) strings.offset.val
  let predicted := ((List.range n).map (afterRow src tab.offset.val i)).toArray.push (atRow src tab.offset.val n)
  return ⟨pos,by
    have namedBytes : ds = pool := Option.some.inj ((poolAt src h ss poolIndex atPool pt).symm.trans names)
    have originalRows := Option.some.inj ((dynamicAt src h ss dynamicIndex atDyn ty).symm.trans table)
    have sourceRows : predicted = request rows i := (retagRows src tab.offset.val n i hi).trans
      (congrArg (request · i) ((origRows src tab.offset.val n _ room (fun j hj => live ⟨j,hj⟩) stop).symm.trans originalRows))
    have sameBase : dyn.offset.val = tab.offset.val := rfl
    have dynCell := cellAt src h ss atDyn
    have poolCell := cellAt src h ss atPool
    have whereDyn := (tableIndex src h ss).symm.trans dynamicIndex
    have wherePool := (namedIndex src h ss _ (owner src h ss shnames atNames nt)).symm.trans poolIndex
    have word : pos+8 ≤ src.size := by dsimp [pos]; omega
    have selected : ShrinkPath.occurrences rows.zipIdx (fun r => r.1.tag.encodeU64.toNat) Prod.snd false = (some i,election.2) := Prod.ext selectedIdx rfl
    have dynAt : parsed.elf.dynamicIdx.bind (parsed.elf.sections[·]?) = some dyn := by rw [dynamicIndex]; exact dynCell
    have poolBinding : parsed.elf.dynstrIdx.bind (parsed.elf.sections[·]?) = some strings := by rw [poolIndex]; exact poolCell
    let st : FlagFileState := ⟨ProgramEditSource.ofInput src parsed,none,none⟩
    have stage : flagPathResult {forceRpath:=true} st text = .ok (.bytes out) := by
      change flagPathResult {forceRpath:=true} st text = .ok (.bytes
        (Encoder.splice src (tab.offset.val+i*16) (Writer.writeU64 15)))
      rw [← sameBase]
      have route : flagPathResult {forceRpath:=true} st text = replaceMultiplePathsBytes {forceRpath:=true} src parsed.elf text := by
        have notes : st.notes = none := rfl
        have read : st.parsed.elf.dynamic = some rows := table
        simp only [flagPathResult,notes,read,Option.getD_some,decide_eq_true many,Bool.true_or,if_true]; rfl
      rw [route]
      unfold replaceMultiplePathsBytes
      simp [withVersionPath, ready, defs, table, names, selected, cell, old, dynAt, poolBinding, tag,
        bind, pure, Except.bind, Except.pure, Layout.dynEntrySize]
      rcases short with early | later
      · rw [if_pos early]; rfl
      · cases h : Adapter.ofElfFile parsed.elf with
        | error err => split <;> rfl
        | ok v =>
          rcases later v h with no | ⟨lo,slot,stored⟩
          · simp [Except.isOk,Except.mapError,no]; rfl
          · have keep := stays src text (dyn.offset.val+i*16) (strings.offset.val+lo)
              (by rw [sameBase]; exact word) stored
            have endAt : strings.offset.val+(lo+text.size) = strings.offset.val+lo+text.size := by omega
            simp [Except.isOk,Except.mapError,slot,endAt,show DynTag.rpath.encodeU64 = 15 by rfl,keep]
    have win := fun a k => extract_frame src pos a k word
    have size : out.size = src.size := Encoder.splice_size ..
    have hh : Parse.parseHeader out = .ok h := (Parse.header_frame size (win 0 64 header)).trans hd
    have sh : Decode.decodeShdrs out h.shoff.val h.shnum.toNat = ss :=
      (sectionFrame out src h fun j => ⟨by rw [size]; exact (headers j).1,(headers j).1,win _ _ (headers j)⟩).trans rfl
    let fresh := image out h ss
    have str (s : SectionHeader) (w : Away src pos s.offset.val s.size.val) :
        Decode.decodeStringTable out s.offset.val s.size.val = Decode.decodeStringTable src s.offset.val s.size.val :=
      congrArg StringTable.mk (win _ _ w)
    have ns := (owner out h ss shnames atNames nt).trans (congrArg some (str shnames nameArea))
    have di' : fresh.dynamicIdx = some di := (tableIndex out h ss).trans whereDyn
    have pi' : fresh.dynstrIdx = some pi := (namedIndex out h ss _ ns).trans wherePool
    have target := imageRead out h ss hh sh
    have renewed : fresh.dynamic = some predicted := (dynamicAt out h ss di' atDyn ty).trans (congrArg some
      (reopen src tab.offset.val i n _ hi room fit (fun j hj => live ⟨j,hj⟩) stop))
    have kept : fresh.dynstr = some ds := (poolAt out h ss pi' atPool pt).trans (congrArg some (str rawPool poolArea))
    refine ⟨parsed,fresh,rows,pool,i,di,pi,parsedSrc,table,names,?_,⟨row,cell,tag,old⟩,dynamicIndex,poolIndex,
      stage,target,di',pi',renewed.trans (congrArg some sourceRows),kept.trans (congrArg some namedBytes),?_⟩
    · exact selectedIdx
    · intro k; simp only [Run.lastDynString,renewed,kept,←sourceRows,←namedBytes,bind,Option.bind]⟩

def realize (src text : ByteArray) : Option {out // Effect src text out} :=
  (source src text).map fun p => ⟨Encoder.splice src p.val (Writer.writeU64 15), p.property⟩

theorem realizes {src text p} (original : source src text = some p) :
    realize src text = some ⟨Encoder.splice src p.val (Writer.writeU64 15), p.property⟩ := by
  simp [realize, original]

end ConstructRetag
