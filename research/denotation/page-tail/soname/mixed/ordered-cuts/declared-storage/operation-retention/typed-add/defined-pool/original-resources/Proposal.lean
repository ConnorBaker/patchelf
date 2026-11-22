import Selected
open Patchelf Elf ClassView Encoder Writer CLI MappedPathSet
namespace DefinedPool
def layout (e edited : ElfFile) (s : PathNameSource) :=
  prepLayoutForEncodeWith (some (s.worlds.foldl (fun p world => max p world.1) 0))
    (syncDtStrszInFile edited) (some (edited.sections.mapIdx fun i _ => some i == e.dynstrIdx))
    (fun t => syncDtAddrTagsInFile t (placedAddress e t)) true

def table (l : ElfFile) (i : Nat) := do
  let d ← l.dynamicIdx
  let header ← l.sections[d]?
  let rows ← l.dynamic
  let row ← rows[i]?
  return (d, (⟨header.offset.val,rows.size*Layout.dynEntrySize⟩ : Span),i,rows,row)

def tail (src : ByteArray) (e : ElfFile) : Span :=
  let n := (FileTrailer.split src e).body.size
  ⟨n,src.size-n⟩

def input (src : ByteArray) (e : ElfFile) (reads : List Span) : FileTrailer.Input :=
  let parts := FileTrailer.split src e
  let t := tail src e
  let cells := (relativeReads t reads).eraseDups
  {parts with holes := parts.holes ++ (cells.map fun r => ⟨t.pos+r.pos,t.pos+r.pos+r.len⟩).toArray}

def symbolExit (src proposed : ByteArray) : Except String ByteArray := do
  need ((← ownedSectionSymbols src) == (← ownedSectionSymbols proposed)) "changed section symbol"
  return proposed

theorem ordinaryStorage (src : ByteArray) (s : PathNameSource) (l : ElfFile) (d : Nat)
    (reads : List Span) (old : s.view.sections[d]? = some original)
    (placed : l.sections[d]? = some current)
    (plain : (original.kind != 6 || original.file.len-current.encodedSize == 0 ||
      !reads.any (Span.mk (original.file.pos+current.encodedSize)
        (original.file.len-current.encodedSize)).overlaps)=true) :
    encodePathStorage src s l d reads=.ok (encodeBody l) := by
  simp only [encodePathStorage,old,placed,plain,if_true,pure,Except.pure]

attribute [local irreducible] encodePathStorage FileTrailer.restore objectProtectionAt
  prepLayoutForEncodeWith ownedSectionSymbols

theorem rawPlacement (src : ByteArray) (e edited l : ElfFile) (s : PathNameSource) (reads : List Span)
    (i d : Nat) (area : Span) (rows : Array DynEntry) (row : DynEntry)
    (shape : layout e edited s=l) (election : table l i=some (d,area,i,rows,row))
    (dyn : l.dynamicIdx=some d)
    (owners : objectProtectionAt src s (pure [tail src e,area])=.ok reads)
    (outside : relativeReads area reads=[])
    (ordinary : encodePathStorage src s l d reads=.ok (encodeBody l))
    (size : (input src e reads).body.size=src.size)
    (holes : ((input src e reads).holes.filter (FileTrailer.hasData src)).isEmpty=true)
    (grows : src.size<encodedFileSize l) :
    placedStringPool {forceRpath:=true} src e edited s (some i)=symbolExit src (encodeBody l) := by
  have changeBody : ((encodeBody l) == (input src e reads).body)=false := by
    change ((encodeBody l).data == (input src e reads).body.data) = false
    apply beq_eq_false_iff_ne.mpr
    intro eq
    have sz := congrArg ByteArray.size (ByteArray.ext eq)
    rw [encodeBody_size_eq,size] at sz
    omega
  have restored : FileTrailer.restore src e (input src e reads) (encodeBody l)=.ok (encodeBody l) := by
    simp [FileTrailer.restore,changeBody,holes,size,pure,Except.pure,bind,Except.bind]
  unfold placedStringPool
  dsimp only [layout] at shape
  simp only [Option.getD_none,shape,Option.bind_some]
  dsimp only [table] at election
  rw [election]
  change objectProtectionAt src s (.ok [tail src e,area])=.ok reads at owners
  dsimp only [tail] at owners
  dsimp only [input,tail] at restored
  simp only [Option.toList_some,List.map_cons,List.map_nil,pure,Except.pure,owners,bind,
    Except.bind,outside,List.eraseDups_nil,List.all_nil,Bool.not_true,Bool.false_eq_true,if_false,dyn,
    ordinary,restored]
  rfl
end DefinedPool
