import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
open Editor Editor.Header Editor.Dynamic
open private require mapped unique from Editor.Dynamic
namespace PngPlacement
def f : Format := ⟨true,false⟩
def programs : Array Entry := #[
  ⟨64,1,⟨0,237196⟩,0,237196,5,65536,0⟩,
  ⟨120,1685382481,⟨0,0⟩,0,0,6,16,0⟩,
  ⟨176,1685382480,⟨209808,4092⟩,209808,4092,4,4,0⟩,
  ⟨232,1,⟨259648,2504⟩,325184,2512,6,65536,0⟩,
  ⟨288,1685382482,⟨259648,2496⟩,325184,2496,4,1,0⟩,
  ⟨344,2,⟨260112,608⟩,325648,608,6,8,0⟩,
  ⟨400,1,⟨327680,376⟩,393216,376,4,65536,0⟩,
  ⟨456,0,⟨0,0⟩,0,0,0,0,0⟩,
  ⟨512,1,⟨393216,4552⟩,458752,4552,6,65536,0⟩]

private def first : Entry := ⟨64,1,⟨0,237196⟩,0,237196,5,65536,0⟩
private def loads : List Entry := (programs.toList.filter (·.kind == 1))
private theorem originalFront : loads.head? = some first := rfl
private theorem firstRow : programs[0]? = some first := rfl
private theorem loadEnd : loads.foldl (fun n p => max n (p.va+p.extent)) 0 = 463304 := rfl
private theorem noPhdr : programs.toList.filter (·.kind == 6) = [] := rfl
private theorem lastLoad : loads.find? (fun l => 524288 < l.va) = none := rfl
private theorem okBind {x : α} {k : α → Except String β} : (Except.ok x >>= k) = k x := rfl
def headerMapping : Except String Unit :=
    (forIn [(Area.mk 0 f.headerSize,0),(Area.mk 64 504,64)] () fun (area,va) _ => do
      let owner ← unique (loads.filter (fun p => p.file.overlaps area)) "ambiguous file header or PHT"
      let (_,atFile) ← mapped programs ⟨va,area.len⟩
      require (owner.file.covers area && owner.info &&& 4 != 0 && atFile == area.pos &&
        pageSizes.all (fun q => !compatible programs q ||
          filePagesWith programs q (fun flags => flags &&& 4 != 0) area.pos va area.len))
        "original mapped header and PHT disagree"
      return ForInStep.yield ())
def bits (spans : List Area) :=
  f.read ⟨(f.encode 64 8).data.mapIdx fun j b => if spans.any (·.covers ⟨32+j,1⟩) then b else 0⟩ 0 8 = .ok 0
def clear (s : MemorySupport) :=
  s.destinations.all fun a => !a.overlaps ⟨64,504⟩ && !a.overlaps ⟨524288,616⟩
def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩
def load (n : Nat) := emit (zeros 56) [(0,f.encode 1 4),(f.programFlags,f.encode 4 4),
  f.putWord 0 (f.rowOffset true) 524288,f.putWord 0 (f.rowAddress true) 524288,f.putWord 0 f.physical 524288,
  f.putWord 0 (f.rowSize true) n,f.putWord 0 f.memorySize n,f.putWord 0 (f.rowAlignment true) 65536]
def assignment (src body : ByteArray) : Writes :=
  let table := (Area.mk 64 504).bytes src ++ load (616+body.size) ++ emit (zeros 56) [(0,f.encode 4 4),(f.programFlags,f.encode 4 4)]
  [(32,f.encode 524288 8),(56,f.encode 11 2),
   (src.size,zeros (524288-src.size) ++ table.copySlice 0 (zeros 616) 0 616 ++ body)]
theorem placed (src body : ByteArray) (ss : Array Entry) (md : List Area) (s : MemorySupport) (spans : List Area)
    (fmt : format src = f) (extent : src.size ≤ 463304) (typ : f.read src 16 2 = .ok 3)
    (headerMap : headerMapping = .ok ()) (mask : bits spans) (safe : clear s = true) (room : 524288+(616+body.size) < f.limit) :
    freshPlace src body programs ss md s spans 4 none (some 4) = .ok (524904,524904,assignment src body) := by
  unfold freshPlace
  simp only [fmt,typ,Option.isSome_none,Bool.false_eq_true,↓reduceIte,Option.getD_none]
  rw [show pageSizes.reverse.find? (compatible programs) = some 65536 by
    simp only [pageSizes,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,List.find?_cons,compatible,←Array.all_toList]; decide]
  simp only [show (programs.toList.filter (·.kind == 1)) = loads from rfl, originalFront,firstRow,loadEnd,noPhdr,show first.base = 64 from rfl,
    show first.va = 0 from rfl,show f.width=8 from rfl,show f.stride true=56 from rfl,
    show programs.size=9 from rfl,show f.pick 28 32 = 32 from rfl,Option.isSome_some,↓reduceIte,
    Nat.reduceMul,Nat.reduceAdd,Nat.zero_add]
  unfold bits at mask
  simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte]
  unfold headerMapping at headerMap
  erw [headerMap]
  have freshAt (n : Nat) : firstFree [] 463304 65536 n = 524288 := by rfl
  have start : max src.size 463304 = 463304 := Nat.max_eq_right extent
  have joint : 524288 ≤ 4194304 + src.size := by omega
  erw [mask]
  simp [okBind,start,freshAt,joint,Nat.not_lt.mpr joint,lastLoad]
  unfold clear at safe
  erw [safe]
  simp [show f.limit=18446744073709551616 from rfl] at *
  simp only [room,decide_true]
  simp only [show programs.any (fun a => a.kind == 3) 0 9 = false by change programs.any _ = false; rw [←Array.any_toList]; decide,
    require,bind,Except.bind,pure,Except.pure,Bool.not_false,↓reduceIte]
  conv => lhs; whnf
  simp [assignment,load,zeros,ByteArray.append_assoc]
  exact ⟨rfl,rfl⟩

deriving instance DecidableEq for Format
deriving instance DecidableEq for Area
deriving instance DecidableEq for Entry
deriving instance DecidableEq for Except
local instance (spans : List Area) : Decidable (bits spans) := by unfold bits; infer_instance

structure Permission (src : ByteArray) (n : Nat) (ps ss : Array Entry) (md : List Area)
    (s : MemorySupport) (spans : List Area) : Prop where
  choice : ∀ body : ByteArray, body.size = n →
    freshPlace src body ps ss md s spans 4 none (some 4) = .ok (524904,524904,assignment src body)
  firstWrites : ∀ body : ByteArray, preserves src spans (assignment src body) = true

/-- Only the two in-file scalar writes need byte permissions when all enrolled intervals end inside the source. -/
private theorem initial (src body : ByteArray) (spans : List Area)
    (bounds : ∀ a ∈ spans, a.stop ≤ src.size)
    (words : preserves src spans [(32,f.encode 524288 8),(56,f.encode 11 2)] = true) :
    preserves src spans (assignment src body) = true := by
  have separate (a : Area) (ha : a ∈ spans) (size : Nat) :
      max src.size a.pos ≥ min (src.size+size) a.stop := by have := bounds a ha; omega
  unfold assignment
  simp only [preserves,List.all_cons,List.all_nil,Bool.and_true] at words ⊢
  have ⟨off,count⟩ := Bool.and_eq_true_iff.mp words
  simp [off,count]; intro a ha; exact Or.inl (separate a ha _)

def resource (src : ByteArray) (n : Nat) (ps ss : Array Entry) (md : List Area)
    (s : MemorySupport) (spans : List Area) : Option (PLift (Permission src n ps ss md s spans)) :=
  if h : ps = programs ∧ format src = f ∧ src.size ≤ 463304 ∧ f.read src 16 2 = .ok 3 ∧ headerMapping = .ok () ∧ bits spans ∧
      clear s = true ∧ 524288+(616+n) < f.limit ∧ spans.all (fun a => a.stop ≤ src.size) ∧
      preserves src spans [(32,f.encode 524288 8),(56,f.encode 11 2)] = true then
    some ⟨by
      obtain ⟨rfl,fmt,eof,typ,headerMap,mask,clearance,width,bounds,words⟩ := h
      exact ⟨fun body size => placed src body ss md s spans fmt eof typ headerMap mask clearance (by simpa only [size] using width),
        fun body => initial src body spans (fun a h => of_decide_eq_true (List.all_eq_true.mp bounds a h)) words⟩⟩
  else none
end PngPlacement
#print axioms PngPlacement.resource
