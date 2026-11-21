import MipsVersionSections
import ParentTransport
open Patchelf Elf ClassView Fields Fields.Columns StoredNeeded MappedRequirements
open VersionSupport.PoolRecords
namespace Fields.VersionGrowth
private instance : Decidable (Apart a b) := by unfold Apart; infer_instance
private instance : Decidable (Frame p m es q) := by unfold Frame; infer_instance

def right (p : PlacementImage) (m : Move) (es : List Fields.Assignment) (f : Format)
    (pages : List LoadPages) (base : Nat) (s : Span) :=
  match pageOrigin pages ⟨s.pos,16⟩ with
  | none => False
  | some off => base≤s.pos ∧ s.pos%4=0 ∧ s.pos+16≤256^f.word ∧
    Frame p m es ⟨off,16⟩ ∧ (Surfaced p ⟨off,16⟩).pos=off

private instance : Decidable (right p m es f pages base s) := by unfold right; split <;> infer_instance

theorem backed (p : PlacementImage) (m : Move) (es : List Fields.Assignment) (hp : Profile p m es)
    (em : p.emit=.ok out) (v : View) (pages : List LoadPages) (base : Nat) (s : Span)
    (h : right p m es v.format pages base s) :
    Backed ⟨v,p.staged,pages,⟨m.payload⟩,base⟩ ⟨v,out,pages,⟨m.payload⟩,base⟩ s := by
  unfold right at h
  cases orig : pageOrigin pages ⟨s.pos,16⟩ with
  | none => simp [orig] at h
  | some off =>
    simp only [orig] at h
    obtain ⟨lo,aligned,fits,resource,pos⟩ := h
    have shift : base+(s.pos-base)=s.pos := by omega
    simp only [Backed,translate,shift]
    refine ⟨lo,aligned,fits,?_⟩
    obtain ⟨b,hb,size,_,_,kept⟩ := image p m es hp
    rw [em] at hb; cases hb
    have old : off+16≤p.staged.size := resource.1
    have new : off+16≤out.size := by omega
    have equal := kept _ resource
    simpa [Image.read,View.runtimeBytes,View.runtimeOrigin,orig,old,new,need,pure,Except.pure,bind,Except.bind,
      Span.bytes,pos] using equal

def materialize (size : Nat) (pages : List LoadPages) (pool : StringTable)
    (e : DemandEntry) : Except String MappedRequirements.Entry := do
  let origin (addr len : Nat) : Except String Span := do
    let some off := pageOrigin pages ⟨addr,len⟩ | throw "no single runtime file origin"
    need (off+len≤size) "runtime file extent exceeds file size"
    return ⟨off,len⟩
  let header ← origin e.address 16
  need (e.occurrences.2.length ≤ (size-header.pos)/16) "invalid version auxiliary descriptor"
  for s in e.reads do
    need (e.address ≤ s.pos && (origin s.pos s.len).toOption == some ⟨header.pos+(s.pos-e.address),s.len⟩)
      "unsupported mapped VERNEED auxiliary backing"
  return ⟨⟨true,⟨header.pos+4,4⟩,pool,pool⟩,e.provider,e.reads,e.requirement⟩

theorem acquired (v : View) (bs : ByteArray) (pages : List LoadPages) (pool : StringTable)
    (h : readDemandChain v bs pages pool base=.ok entries) :
    readChain v bs pages pool base=entries.mapM (materialize bs.size pages pool) := by
  unfold readChain
  rw [h]
  rfl

/-- Predict the actual contiguous-origin reader using only source records on the planned pages.
The new pool and output size come from the same placement as the linked observer. -/
def mappedPlan (p : PlacementImage) (m : Move) (es : List Fields.Assignment) (hp : Profile p m es)
    (v : View) (pages : List LoadPages) (base : Nat) : Except String
      {rows // ∀ out, p.emit=.ok out → readChain v out pages ⟨m.payload⟩ base=.ok rows} := do
  let a : Image := ⟨v,p.staged,pages,⟨m.payload⟩,base⟩
  match source : readDemandChain v p.staged pages ⟨m.payload⟩ base with
  | .error e => throw e
  | .ok entries =>
    if held : ∀ e∈entries, base≤e.address ∧ ∀ s∈e.reads, right p m es v.format pages base s then
      match sites : entries.mapM (materialize (p.staged.size+p.advance) pages ⟨m.payload⟩) with
      | .error e => throw e
      | .ok rows =>
        return ⟨rows,by
          intro out em
          let b : Image := ⟨v,out,pages,⟨m.payload⟩,base⟩
          obtain ⟨z,hz,size,_,_,_⟩ := image p m es hp
          rw [em] at hz; cases hz
          have kept (e) (he : e∈entries) : ValidEntry a b e :=
            ⟨fun s hs => backed p m es hp em v pages base s ((held e he).2 s hs),
             fun _ _ _ h => h,fun _ _ _ _ _ h => h⟩
          have result := chain_ok a b rfl (by change p.staged.size ≤ out.size; omega) source kept
          have same : entries.map (moveEntry a b)=entries := by
            apply Eq.trans _ (List.map_id entries)
            apply List.map_congr_left
            intro e he
            have first := (held e he).1
            have tail : e.reads.map (move a b)=e.reads := by
              apply Eq.trans _ (List.map_id e.reads)
              apply List.map_congr_left
              intro s hs
              have lo : base≤s.pos := (kept e he).1 s hs |>.1
              obtain ⟨pos,len⟩ := s
              change base≤pos at lo
              simp only [move,translate,a,b,id_eq]
              congr 1; omega
            simp [moveEntry,translate,a,b,tail,Nat.add_sub_of_le first]
          rw [same] at result
          rw [acquired v out pages ⟨m.payload⟩ result,size]
          exact sites⟩
    else throw "planned mapped VERNEED crosses a changed record"

end Fields.VersionGrowth
#print axioms Fields.VersionGrowth.mappedPlan
