import Wire
open Patchelf Elf ClassView MappedPathSet CLI Encoder
namespace DefinedPool

structure Source (b raw : ByteArray) (e : ElfFile) where
  original : Entry b e
  image : ElfFile
  planned : DefinitionArea
  stage : separateOrdinaryPool {forceRpath:=true} b e raw true =
    moveOrdinaryPoolUsing b e raw (fun _ => symbolExit b (encodeBody image)) true true
  names : planned.denote original.roles.view.format (encodeBody image) =
    .ok ⟨planned.index,original.area.table.bytes b,original.names⟩

attribute [local irreducible] pathNameSource ResolutionCache.cacheOwner validateImageSections
  supported definedPoolReads cleanup check parse keepsPathSuffix PathOccurrences.check
private theorem okBind {α β} (x : α) (f : α → Except String β) : (Except.ok x >>= f)=f x := rfl
private theorem sameTable (ds st : StringTable) (h : ds.bytes=st.bytes) : ds=st := by
  cases ds; cases st; congr

private theorem atOriginal (old : pathNameSource b=.ok (some s)) (f g : PathNameSource → Except String ByteArray)
    (same : f s=g s) : moveOrdinaryPoolUsing b e raw f true true=moveOrdinaryPoolUsing b e raw g true true := by
  simp only [moveOrdinaryPoolUsing,old,okBind,same]

private def demand (p : Prop) [Decidable p] (why : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error why

/-- Qualify from original readers, typed layout, original object demands and
section ownership only. No output file, encoder invocation or future reader. -/
def qualify (b raw : ByteArray) (e : ElfFile) : Except String (Source b raw e) := do
  let q ← fromOriginal b e
  let ⟨rows,tableRead⟩ ← StoredNeeded.stored e.dynamic
  let ⟨ds,poolRead⟩ ← StoredNeeded.stored e.dynstr
  let ⟨plain⟩ ← demand ((e.findIdxByName ResolutionCache.sectionName.toUTF8).isNone=true) "named cache"
  let ⟨nonempty⟩ ← demand (ds.bytes.isEmpty=false) "empty source pool"
  let ⟨fresh⟩ ← demand (ds.findOffsetOf raw=none) "already stored spelling"
  let ⟨linked⟩ ← demand (ds.bytes=q.area.strings.bytes b) "typed and versioned source pools disagree"
  let paths := ShrinkPath.occurrences rows.zipIdx (·.1.tag.encodeU64.toNat) Prod.snd false
  let ⟨i,sel⟩ ← StoredNeeded.stored paths.1
  let ⟨other⟩ ← demand (paths.2=none) "second path"
  have chosen : paths=(some i,none) := Prod.ext sel other
  let rs := reassign rows i ⟨.rpath,ds.bytes.size.toUInt64⟩
  let edit := dynamicTableImage e rs (some (chosenPool ds raw))
  let l := layout e edit q.roles
  let ⟨t,ht⟩ ← StoredNeeded.stored (table l i)
  let (d,area,j,rows',row) := t
  let ⟨atIndex⟩ ← demand (j=i ∧ l.dynamicIdx=some d) "planned DYNAMIC owner"
  have elected : table l i=some (d,area,i,rows',row) := by simpa only [atIndex.1] using ht
  let ⟨reads,owned⟩ ← StoredNeeded.marked (objectProtectionAt b q.roles (pure [tail b e,area]))
  let ⟨outside⟩ ← demand (relativeReads area reads=[]) "DYNAMIC object overlap"
  let ⟨o,ho⟩ ← StoredNeeded.stored (q.roles.view.sections[d]?)
  let ⟨p,hp⟩ ← StoredNeeded.stored (l.sections[d]?)
  let ⟨regular⟩ ← demand ((o.kind != 6 || o.file.len-p.encodedSize==0 ||
      !reads.any (Span.mk (o.file.pos+p.encodedSize) (o.file.len-p.encodedSize)).overlaps)=true)
      "initialized DYNAMIC tail"
  let parts := input b e reads
  let ⟨whole⟩ ← demand (parts.body.size=b.size) "input trailer"
  let ⟨empty⟩ ← demand ((parts.holes.filter (FileTrailer.hasData b)).isEmpty=true) "populated hole"
  let ⟨growth⟩ ← demand (b.size<encodedFileSize l) "no body growth"
  let proposed := rawPlacement b e edit l q.roles reads i d area rows' row rfl elected atIndex.2 owned outside
    (ordinaryStorage _ _ _ _ _ ho hp regular) whole empty growth
  let sep := single b raw {forceRpath:=true} e rows ds i plain tableRead poolRead nonempty fresh chosen
  let ⟨si, _⟩ ← StoredNeeded.stored l.dynstrIdx
  let ⟨vdIn⟩ ← demand (q.area.index<l.sections.size) "missing planned VERDEF"
  let ⟨dsIn⟩ ← demand (si<l.sections.size) "missing planned STRTAB"
  let vd : Fin l.sections.size := ⟨q.area.index,vdIn⟩
  let st : Fin l.sections.size := ⟨si,dsIn⟩
  let ⟨owners⟩ ← demand (lastOwner l vd ∧ lastOwner l st) "overwriting a version section"
  let ⟨tableBytes⟩ ← demand (l.sections[vd.val].writeContent=q.area.table.bytes b) "changed VERDEF table"
  let contents ← (show Except String (PLift (l.sections[st.val].content=SectionContent.strtab (chosenPool ds raw))) from do
    match h : l.sections[st.val].content with
    | .strtab p =>
      let ⟨same⟩ ← demand (p.bytes=(chosenPool ds raw).bytes) "typed placement changed pool"
      return ⟨congrArg SectionContent.strtab (sameTable _ _ same)⟩
    | _ => throw "planned STRTAB has wrong kind")
  return ⟨q,l,⟨q.area.index,q.area.count,storage l.sections[vd.val],storage l.sections[st.val]⟩,
    sep.trans (atOriginal q.source _ _ proposed),q.rawReferents ds raw l vd st q.area.index linked
      owners.1 owners.2 tableBytes contents.down⟩
end DefinedPool
