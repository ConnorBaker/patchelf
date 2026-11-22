import Forecast
import Patchelf.Elf.FileTrailer
import Patchelf.Elf.ByteRoundtrip
import Patchelf.Elf.SourceInsertion.Prefix
import Patchelf.Elf.StoredNeeded
open Patchelf Elf Encoder ClassView LoadTail Fields.Columns StoredNeeded
namespace ZeroForecast

/-- Geometry and declared counts are checked on the proposed typed layout. -/
structure Tables (e : ElfFile) : Prop where
  synced : e.dynStrszCoherent
  ready : layoutAlreadyValid e=true
  apart : e.spliceRegionsDisjoint

theorem Tables.encoded (a : Tables e) :
    let b := encodeBody e
    b.extract 0 64=e.header.write ∧
    (Span.mk e.header.phoff.val (e.phdrs.size*Layout.phdrSize)).bytes b=writeArray ProgramHeader.write e.phdrs ∧
    (Span.mk e.header.shoff.val (e.sections.size*Layout.shdrSize)).bytes b=writeArray SectionHeader.write (e.sections.map toShdr) := by
  have sync := syncDtStrszInFile_eq_id e a.synced
  have same : encode e = encodeBody e := by rw [encode_eq,sync,prepLayoutForEncode_of_layoutAlreadyValid a.ready]
  rw [←same]
  exact ⟨extract_encode_eq_header_write e sync a.ready a.apart,
    extract_encode_eq_phdrs_writer e sync a.ready a.apart,extract_encode_eq_shdrs_writer e sync a.ready a.apart⟩

theorem rawRestored (src : ByteArray) (old e : ElfFile) (parts : FileTrailer.Input)
    (full : parts.body.size=src.size) (empty : (parts.holes.filter (FileTrailer.hasData src)).isEmpty=true)
    (larger : src.size<encodedFileSize e) :
    FileTrailer.restore src old parts (encodeBody e)=.ok (encodeBody e) := by
  have ne : (encodeBody e == parts.body)=false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have sz := congrArg ByteArray.size ((byteArrayLawfulBEq).eq_of_beq h)
    rw [encodeBody_size_eq,full] at sz
    omega
  simp [FileTrailer.restore,ne,empty,full,pure,Except.pure]
  rfl

theorem tables_callbacks (hdr : ByteArray) (size : Nat) (id : identify hdr = .ok f)
    (room : f.header.size ≤ hdr.size)
    (fit : Fields.Columns.HeaderFits f size (f.field hdr f.header 0))
    (p q s t : Format → Nat → Slot → Nat)
    (hp : ∀ i < f.field hdr f.header 0 .phnum,
      p f (f.field hdr f.header 0 .phoff + i * f.program.size) =
      q f (f.field hdr f.header 0 .phoff + i * f.program.size))
    (hs : ∀ i < f.field hdr f.header 0 .shnum,
      s f (f.field hdr f.header 0 .shoff + i * f.sectionTable.size) =
      t f (f.field hdr f.header 0 .shoff + i * f.sectionTable.size)) :
    viewTables hdr size p s = viewTables hdr size q t := by
  have kind : (f.field hdr f.header 0 .kind == 2 || f.field hdr f.header 0 .kind == 3)=true := by
    rcases fit.kind with eq|eq <;> simp [eq]
  unfold viewTables
  simp only [id,bind,Except.bind,pure,Except.pure]
  simp only [if_pos room,kind,ite_true]
  simp only [if_pos fit.pht,if_pos fit.sht]
  simp only [fit.ph,fit.sh,beq_self_eq_true,if_pos fit.names,fit.ver,fit.eh,Bool.and_self,ite_true]
  have changeRows {n : Nat} {α : Type} (a : α) (g z : Nat → α → Except String (ForInStep α))
      (same : ∀ i<n, ∀ b, g i b = z i b) : forIn [:n] a g = forIn [:n] a z := by
    simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
      Nat.sub_zero,Nat.add_one_sub_one,Nat.div_one,←List.range_eq_range']
    exact List.forIn'_congr rfl rfl (fun i hi acc => same i (List.mem_range.mp hi) acc)
  congr 1
  · apply changeRows
    intro i hi b
    simp only [hp i hi]
  · funext vs
    congr 1
    apply changeRows
    intro i hi b
    simp only [hs i hi]

abbrev wide : Format := ⟨true,false⟩
abbrev hval (e : ElfFile) := wide.field e.header.write wide.header 0
abbrev prog (e : ElfFile) (f : Format) (off : Nat) :=
  f.field (writeArray ProgramHeader.write e.phdrs) f.program (off-e.header.phoff.val)
abbrev sect (e : ElfFile) (f : Format) (off : Nat) :=
  f.field (writeArray SectionHeader.write (e.sections.map toShdr)) f.sectionTable (off-e.header.shoff.val)
abbrev preview (e : ElfFile) := viewTables e.header.write (encodedFileSize e) (prog e) (sect e)

structure Header (e : ElfFile) : Prop where
  ident : identify e.header.write=.ok wide
  fits : HeaderFits wide (encodedFileSize e) (hval e)
  po : hval e .phoff=e.header.phoff.val
  so : hval e .shoff=e.header.shoff.val
  pn : hval e .phnum=e.phdrs.size
  sn : hval e .shnum=e.sections.size

private theorem row (b table : ByteArray) (f : Format) (sc : Schema) (n pos i : Nat)
    (same : (Span.mk pos (n*sc.size)).bytes b=table) (fit : pos+n*sc.size≤b.size) (inside : i<n) :
    f.field table sc (i*sc.size)=f.field b sc (pos+i*sc.size) := by
  funext k
  have bounds := (sc.locate_bounds 0 k).2
  have tail := Nat.mul_le_mul_right sc.size (Nat.succ_le_of_lt inside)
  rw [Nat.succ_mul] at tail
  rw [←same]
  simp only [Format.field,sc.locate_offset k (i*sc.size),sc.locate_offset k (pos+i*sc.size)]
  simpa only [Nat.add_assoc] using (Span.mk pos (n*sc.size)).read_bytes b fit f
    (i*sc.size+(sc.locate k 0).pos) (sc.locate k 0).len (by dsimp;omega)

theorem Tables.views (a : Tables e) (g : Header e) :
    preview e=view (encodeBody e) ∧ ∀ i<e.phdrs.size,
    prog e wide (e.header.phoff.val+i*wide.program.size)=wide.field (encodeBody e) wide.program (e.header.phoff.val+i*wide.program.size) := by
  obtain ⟨hdr,pr,se⟩ := a.encoded
  have bound : 64≤(encodeBody e).size := encodeBody_size_ge_ehdr _
  have hId : identify (encodeBody e)=.ok wide := by
    rw [←identify_prefix (n:=64) (by decide),hdr];exact g.ident
  have hrow : wide.field (encodeBody e) wide.header 0 = hval e := by
    funext slot
    rw [←wide.field_bytes _ wide.header 0 (by exact bound) slot]
    change wide.field ((encodeBody e).extract 0 64) wide.header 0 slot=_
    rw [hdr]
  have p (i) (hi : i<e.phdrs.size) := row _ _ wide wide.program _ _ i pr
    (encodeBody_size_eq e ▸ phdr_end_le_encodedFileSize e) hi
  have s (i) (hi : i<e.sections.size) := row _ _ wide wide.sectionTable _ _ i se
    (encodeBody_size_eq e ▸ shdr_end_le_encodedFileSize e) hi
  have program (i) (hi : i<e.phdrs.size) :
      prog e wide (e.header.phoff.val+i*wide.program.size)=wide.field (encodeBody e) wide.program (e.header.phoff.val+i*wide.program.size) := by
    simpa only [prog,Nat.add_sub_cancel_left] using p i hi
  refine ⟨?_,program⟩
  unfold preview view
  rw [←encodeBody_size_eq e]
  refine Eq.trans (tables_callbacks _ _ g.ident (by rw [ElfHeader.write_size];decide)
    (encodeBody_size_eq e ▸ g.fits) (prog e) (fun f => f.field (encodeBody e) f.program)
      (sect e) (fun f => f.field (encodeBody e) f.sectionTable) ?_ ?_) ?_
  · intro i hi
    change i<hval e .phnum at hi;rw [g.pn] at hi
    change prog e wide (hval e .phoff+i*wide.program.size)=wide.field _ _ (hval e .phoff+i*wide.program.size)
    rw [g.po];exact program i hi
  · intro i hi
    change i<hval e .shnum at hi;rw [g.sn] at hi
    change sect e wide (hval e .shoff+i*wide.sectionTable.size)=wide.field _ _ (hval e .shoff+i*wide.sectionTable.size)
    rw [g.so]
    simpa only [sect,Nat.add_sub_cancel_left] using s i hi
  · have room : wide.header.size≤e.header.write.size := by rw [ElfHeader.write_size];decide
    simp only [viewTables,g.ident,hId,bind,Except.bind,hrow,if_pos room,
      if_pos (show wide.header.size≤(encodeBody e).size from bound)]

theorem activations (v : View) (a b : Nat → Slot → Nat) (mode : ProgramTableUse)
    (same : ∀ i<v.segments.size, a i=b i) : activeWorlds v a mode=activeWorlds v b mode := by
  have rows : (List.range v.segments.size).map a=(List.range v.segments.size).map b :=
    List.map_congr_left (fun i h => same i (List.mem_range.mp h))
  cases mode <;> simp only [activeWorlds,phtWorlds,rows]

/-- The unmaterialized producer supplies the original virtual-coordinate and layer lookup.
On successful election the two readers agree despite their different errors on missing page worlds. -/
theorem selected (a : Tables e) (g : Header e) (source : preview e=.ok v)
    (shape : v.format=wide ∧ v.pht.pos=e.header.phoff.val ∧ v.segments.size=e.phdrs.size)
    (hit : plannedWorld e mode=.ok (v,ls,origin)) : world (encodeBody e) mode 4096=.ok (v,ls,origin) := by
  obtain ⟨seen,program⟩ := a.views g
  have fresh := seen.symm.trans source
  have eq := activations v (fun i => prog e v.format (v.phBase i))
    (fun i => v.format.field (encodeBody e) v.format.program (v.phBase i)) mode (by
      intro i hi
      simpa only [View.phBase,shape.1,shape.2.1] using program i (shape.2.2 ▸ hi))
  unfold plannedWorld at hit
  change (do let (u : View) ← preview e; _) = _ at hit
  simp only [source,bind,Except.bind] at hit
  unfold world
  simp only [fresh,bind,Except.bind]
  dsimp only [prog] at eq
  rw [eq] at hit
  cases h : activeWorlds v (fun i => v.format.field (encodeBody e) v.format.program (v.phBase i)) mode with
  | error why => simp [h] at hit
  | ok ws =>
    rw [h] at hit
    cases hfind : ws.lookup 4096 with
    | none => simp [hfind] at hit
    | some x =>
      cases x with
      | nil => simp [hfind] at hit
      | cons x xs =>
        cases xs with
        | nil => simpa only [hfind] using hit
        | cons _ _ => simp [hfind] at hit

theorem restored (a : Tables e) (g : Header e) (source : preview e=.ok v)
    (shape : v.format=wide ∧ v.pht.pos=e.header.phoff.val ∧ v.segments.size=e.phdrs.size)
    (hit : plannedWorld e mode=.ok (v,ls,origin))
    (full : parts.body.size=src.size) (empty : (parts.holes.filter (FileTrailer.hasData src)).isEmpty=true)
    (larger : src.size<encodedFileSize e) (old : ElfFile) :
    ∃ b, FileTrailer.restore src old parts (encodeBody e)=.ok b ∧ world b mode 4096=.ok (v,ls,origin) ∧
      ∀ x, point b ls x=planPoint e ls x :=
  ⟨_,rawRestored _ _ _ _ full empty larger,selected a g source shape hit,point_eq e ls⟩

/-- All decisions inspect the source, a typed proposal, or data serialized out of that proposal.
The restored file and its re-elected observations appear only in the erased proof. -/
def qualifiesWorld (src : ByteArray) (old e : ElfFile) (mode : ProgramTableUse) :
    Except String { choice : View × List LoadPages × Nat //
      ∃ b, FileTrailer.restore src old (FileTrailer.split src old) (encodeBody e)=.ok b ∧
        world b mode 4096=.ok choice ∧ ∀ x, point b choice.2.1 x=planPoint e choice.2.1 x} := do
  let parts := FileTrailer.split src old
  let needP (p : Prop) [Decidable p] (message : String) : Except String (PLift p) :=
    if h : p then .ok ⟨h⟩ else .error message
  let ⟨geo⟩ ← needP (e.dynStrszCoherent ∧ layoutAlreadyValid e=true ∧ e.spliceRegionsDisjoint) "layout crosses encoder regions"
  let ⟨tails⟩ ← needP (parts.body.size=src.size ∧ (parts.holes.filter (FileTrailer.hasData src)).isEmpty=true ∧
    src.size<encodedFileSize e) "restoration has original data to place or body does not grow"
  let ⟨f,id⟩ ← marked (identify e.header.write)
  let ⟨fmt⟩ ← needP (f.wide=true ∧ f.msb=false) "unsupported encoded class"
  have same : f=wide := by cases f; simp_all [wide]
  let h := hval e
  let ⟨shape⟩ ← needP ((h .kind=2 ∨ h .kind=3) ∧ h .version=1 ∧ h .ehsize=64 ∧ h .phentsize=56 ∧ h .shentsize=64 ∧
    h .shstrndx<h .shnum ∧ h .phoff=e.header.phoff.val ∧ h .shoff=e.header.shoff.val ∧
    h .phnum=e.phdrs.size ∧ h .shnum=e.sections.size) "serialized count or origin"
  have geom : Header e := by
    obtain ⟨kind,ver,eh,ph,sh,names,po,so,pn,sn⟩ := shape
    exact ⟨same ▸ id,⟨encodedFileSize_ge_ehdr _,kind,ver,eh,ph,sh,names,
    by change h .phoff+h .phnum*h .phentsize≤_;rw [po,pn,ph]; exact phdr_end_le_encodedFileSize e,
    by change h .shoff+h .shnum*h .shentsize≤_;rw [so,sn,sh]; exact shdr_end_le_encodedFileSize e⟩,po,so,pn,sn⟩
  let ⟨v,hv⟩ ← marked (preview e)
  let ⟨identity⟩ ← needP (v.format.wide=true ∧ v.format.msb=false ∧ v.pht.pos=e.header.phoff.val ∧
    v.segments.size=e.phdrs.size) "elected table origin"
  have fv : v.format=wide := by
    cases vf : v.format with
    | mk a b =>
      have w := identity.1;have m := identity.2.1
      rw [vf] at w m;change a=true at w;change b=false at m;rw [w,m]
  let result ← marked (activeWorlds v (fun i => prog e v.format (v.phBase i)) mode)
  match hls : result.val.lookup 4096 with
  | some [(ls,o)] =>
    have hit : plannedWorld e mode=.ok (v,ls,o) := by
      unfold plannedWorld
      change (do let u ← preview e; _) = _
      simp only [hv,bind,Except.bind]
      have rs := result.property
      dsimp only [prog] at rs
      rw [rs]
      simp only [hls];rfl
    return ⟨(v,ls,o),restored ⟨geo.1,geo.2.1,geo.2.2⟩ geom hv ⟨fv,identity.2.2⟩ hit tails.1 tails.2.1 tails.2.2 old⟩
  | _ => throw "no unique 4 KiB activation"

end ZeroForecast
