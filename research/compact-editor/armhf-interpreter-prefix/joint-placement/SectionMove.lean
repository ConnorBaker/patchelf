import SectionMoveOriginal
open ElfTheory Editor Editor.Header
set_option maxHeartbeats 2500000

namespace ElfTheory.FirstPath
theorem bindMove {α : Type} (k : Writes × Writes → Option α) :
    (moveSection? src f ss old dest ix held payload >>= k) =
    (Dynamic.sectionSymbolFields src ss old ix dest.va dest.file.len held payload).toOption.bind
      (fun xs => k (coordinates f false dest,xs)) := by
  unfold moveSection?
  simp only [bind_assoc,pure_bind] <;> rfl

theorem sameBind (src name : ByteArray) (o : Removal.Original src true) (p : Entry)
    {i at_ : Nat} (loc : ExtendedLoad.Offer src o.root.programs i at_ (p.file.len+name.size+1)) (extra : List Area) :
    beforeBind? src name o p loc extra = bind? src name o p loc extra := by
  simp only [beforeBind?,bind?,bindMove]
  rfl
end ElfTheory.FirstPath

namespace ElfPairExtent
theorem sameOffer (src path interp : ByteArray) (s : Source src) (c : Extent) (d : Option (Area × Entry)) (i pad : Nat) :
    beforeOffer src path interp s c d i pad = offer src path interp s c d i pad := by
  simp only [beforeOffer,offer,ElfTheory.FirstPath.bindMove]
  rfl
end ElfPairExtent

def main : List String → IO UInt32
  | a::b::rest => do
    let x ← IO.FS.readBinFile a
    let y ← IO.FS.readBinFile b
    let .ok ((_,px),(_,sx)) := readDirectory x | return 1
    let .ok ((_,py),(_,sy)) := readDirectory y | return 1
    let some ox := Removal.original? x true | return 1
    let some oy := Removal.original? y true | return 1
    if px != py || sx != sy || ox.rows != oy.rows || ox.lines != oy.lines || ox.tables != oy.tables ||
        ResolutionNote.state x != ResolutionNote.state y then return 1
    main rest
  | [] => return 0
  | _ => return 2
