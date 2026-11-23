import Editor.Dynamic
namespace Editor.I386Placement
open Header Dynamic
def fmt : Format := ⟨false,false⟩
def programs : Array Entry := #[
  ⟨52,6,⟨52,256⟩,134512692,256,5,4,0⟩,
  ⟨84,3,⟨308,19⟩,134512948,19,4,1,0⟩,
  ⟨116,1,⟨0,1336⟩,134512640,1336,5,4096,0⟩,
  ⟨148,1,⟨1336,288⟩,134518072,292,6,4096,0⟩,
  ⟨180,2,⟨1348,240⟩,134518084,240,6,4,0⟩,
  ⟨212,4,⟨328,68⟩,134512968,68,4,4,0⟩,
  ⟨244,1685382480,⟨1212,28⟩,134513852,28,4,4,0⟩,
  ⟨276,1685382481,⟨0,0⟩,0,0,6,4,0⟩]
def loads := programs.toList.filter (·.kind == 1)
def table (src : ByteArray) :=
  shiftPhdr fmt ((Area.mk 52 256).bytes src) 0 8192 134520832 288
def plan (src payload : ByteArray) :=
  placedPayload src.size 8 loads fmt payload (table src) 52 288 28 true 8192 0 8192 134520832 288 (288+payload.size) 4096

theorem firstFree_unclaimed (rs : List Area) (start align len : Nat)
    (clear : ∀ r ∈ rs, r.overlaps ⟨Header.firstFree [] start align len,len⟩ = false) :
    Header.firstFree rs start align len = Header.firstFree [] start align len := by
  unfold Header.firstFree at *
  dsimp at *
  generalize ((start+max 1 align-1)/max 1 align*max 1 align) = x at *
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    simp only [List.foldl_cons,clear a (by simp),Bool.false_eq_true,↓reduceIte]
    exact ih fun r hr => clear r (by simp [hr])

theorem frames : headerFrames programs loads 134512640 52 ⟨52,256⟩ 4096 = .ok () := by rfl

def first : Entry := ⟨116,1,⟨0,1336⟩,134512640,1336,5,4096,0⟩
theorem limits : originalLoads loads first fmt 288 = true := by decide
theorem finish (src payload : ByteArray) (ss : Array Entry) (metadata : List Area) (support : MemorySupport)
    (occupied : List Area) (endVA : Nat) (hs : src.size = 7328) (hlen : payload.size = 27)
    (reloc : support.destinations.all (fun d => !d.overlaps ⟨134512692,256⟩ && !d.overlaps ⟨134520832,288⟩) = true) :
    finishAt src payload programs ss metadata support fmt first ⟨52,256⟩ 4096 4096 4096 0 288 8192 endVA occupied
      = .ok (plan src payload) := by
  unfold finishAt
  simp only [hs,hlen,Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub, show 864 ≤ 4194304 by decide, ↓reduceIte, first]
  simp only [←Array.all_toList]
  simp only [show fmt.stride true = 32 from rfl,Nat.reduceAdd,reloc]
  simp only [plan,hs,hlen]
  rfl

theorem profile (k : OriginalLayout → Except String α) : originalLayout fmt (.ok 2) programs 1 (some 4096) k = k ⟨first,⟨52,256⟩,4096,4096,4096⟩ := by
  unfold originalLayout
  dsimp only
  have head : loads.head? = some first := by rfl
  have row : programs[0]? = some ⟨52,6,⟨52,256⟩,134512692,256,5,4,0⟩ := by rfl
  erw [head]
  simp only []
  rw [row]
  simp only []
  erw [limits]
  have page : pageSizes.reverse.find? (compatible programs) = some 4096 := by
    simp only [pageSizes, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.find?_cons,compatible,←Array.all_toList]
    decide
  rw [page]
  simp only []
  erw [frames]
  conv => lhs; whnf
  rfl

theorem selectRange (ss : Array Entry) (support : MemorySupport)
    (space : ∀ r ∈ allocationOccupancy programs ss support 4096 true, r.overlaps ⟨134520832,315⟩ = false) :
    firstFree (allocationOccupancy programs ss support 4096 true) (134512640+7328) 4096 315 = 134520832 := by
  have pos : firstFree [] (134512640+7328) 4096 315 = 134520832 := by decide
  rw [←pos]
  exact firstFree_unclaimed _ _ _ _ (by rwa [pos])

attribute [local irreducible] finishAt allocationOccupancy offsetBits Header.firstFree plan

theorem coordinates_ok (src payload : ByteArray) (ps ss : Array Entry) (metadata : List Area)
    (support : MemorySupport) (srcSize rawSize bits alignment : Nat) (pageSize : Option Nat)
    (f : Format) (first : Entry) (pht : Area) (page loadAlign align : Nat) :
    placeGroup src payload ps ss metadata support srcSize rawSize (.ok bits) alignment pageSize f
        ⟨first,pht,page,loadAlign,align⟩ =
      let loads := ps.toList.filter (·.kind == 1)
      let endVA := loads.foldl (fun m p => max m (p.va+p.extent)) 0
      let occupied := allocationOccupancy ps ss support page pageSize.isSome
      let start := if pageSize.isSome then first.va+srcSize else max (first.va+srcSize) endVA
      let pad := bits%align
      let poolStart := roundUp (pad+(pht.len+f.stride true)) (max 1 alignment)
      let jointOff := firstFree occupied start align (poolStart+rawSize)-first.va
      finishAt src payload ps ss metadata support f first pht page loadAlign align pad poolStart jointOff endVA occupied := by
  rfl

theorem chosenGroup (src payload : ByteArray) (ss : Array Entry) (metadata : List Area) (support : MemorySupport)
    (hs : src.size = 7328)
    (hlen : payload.size = 27)
    (space : ∀ r ∈ allocationOccupancy programs ss support 4096 true, r.overlaps ⟨134520832,315⟩ = false)
    (reloc : support.destinations.all (fun d => !d.overlaps ⟨134512692,256⟩ && !d.overlaps ⟨134520832,288⟩) = true) :
    placeGroup src payload programs ss metadata support 7328 27 (.ok 0) 1 (some 4096) fmt ⟨first,⟨52,256⟩,4096,4096,4096⟩ = .ok (plan src payload) := by
  rw [coordinates_ok]
  dsimp only
  have empty := selectRange ss support space
  simp only [Option.isSome_some, ↓reduceIte, show first.va = 134512640 from rfl,
    show fmt.stride true = 32 from rfl,Nat.zero_mod,Nat.zero_add,Nat.reduceAdd, Nat.max_self]
  simp only [roundUp,Nat.reduceAdd,Nat.reduceSub,Nat.div_one,Nat.mul_one]
  rw [show firstFree (allocationOccupancy programs ss support 4096 true) 134519968 4096 315 = 134520832 from empty]
  simp only [Nat.reduceSub]
  apply finish <;> assumption

theorem actual (src payload : ByteArray) (ss : Array Entry) (metadata : List Area) (support : MemorySupport)
    (spans : List Area) (hf : format src = fmt) (hs : src.size = 7328)
    (ht : fmt.read src 16 2 = .ok 2) (hlen : payload.size = 27)
    (unobserved : offsetBits fmt (fmt.encode 52 4) 28 spans = .ok 0)
    (space : ∀ r ∈ allocationOccupancy programs ss support 4096 true, r.overlaps ⟨134520832,315⟩ = false)
    (reloc : support.destinations.all (fun d => !d.overlaps ⟨134512692,256⟩ && !d.overlaps ⟨134520832,288⟩) = true) :
    freshPlace src payload programs ss metadata support spans 1 (some 4096) = .ok (plan src payload) := by
  unfold freshPlace
  simp only [hf,ht,profile]
  simp only [hs,hlen,show fmt.width = 4 from rfl,show fmt.pick 28 32 = 28 from rfl,unobserved]
  exact chosenGroup src payload ss metadata support hs hlen space reloc
end Editor.I386Placement
