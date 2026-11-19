import ProjectedObservation
namespace ElfDenotation.PageWindowResources
open Growth Growth.FormatSpec NameOnly.RuntimeCore GlibcPHTObserver ProjectedObservation

def isRX (p : Program) : Bool := p.kind.val == 1 && p.flags.val == 5

structure Row where
  rx : Bool
  fits : Bool
  window : Bool
  elected : Option Nat

/-- A row contributes separately to the RX window and the ordered glibc PHT election. -/
def row (h : HeaderValues .elf64) (fileSize page address : Nat) (p : Program) : Row :=
  ⟨isRX p, !(p.kind.val == 6) && loadFits page h.phoff.val p,
    isRX p && covers page h.phoff.val h.phnum.val p &&
    (linkAddress page h.phoff.val p == address) &&
    decide (mapOff page p ≤ h.phoff.val ∧
      mapOff page p + (mapEnd page p - mapStart page p) ≤ fileSize ∧
      0 < mapEnd page p - mapStart page p),
    if covers page h.phoff.val h.phnum.val p && linkAddress page h.phoff.val p != 0
    then some (linkAddress page h.phoff.val p) else none⟩

private theorem elected_scan (h : HeaderValues .elf64) (fileSize page address : Nat) (ps : List Program) :
    ((ps.map (row h fileSize page address)).findSome? Row.elected).getD 0 =
      scan page h.phoff.val h.phnum.val ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases cover : covers page h.phoff.val h.phnum.val p = true
    · by_cases zero : linkAddress page h.phoff.val p = 0
      · simp [row,scan,cover,zero,ih]
      · have nonzero : (linkAddress page h.phoff.val p != 0) = true := by simpa using zero
        simp [row,scan,cover,nonzero,zero]
    · simp [row,scan,cover,ih]

def resources (h : HeaderValues .elf64) (fileSize page address : Nat) (rows : List Row) : Bool :=
  (0 < page && 2 ^ Nat.log2 page == page) &&
  (h.kind.val == 3 && h.machine.val == 183 && h.phentsize.val == 56 &&
    h.phnum.val == rows.length) &&
  decide (h.phoff.val + h.phnum.val * 56 < 2^64 ∧ h.phoff.val + h.phnum.val * 56 ≤ fileSize) &&
  (address != 0 && address % 8 == 0 && decide (address < 2^64)) &&
  rows.all Row.fits &&
  ((rows.findSome? Row.elected).getD 0 == address) &&
  match rows.filter Row.rx with
  | [r] => r.window
  | _ => false

theorem observe_of_resources (file : Buffer) (im : SharedDocument.Image) (page address : Nat)
    (admitted : resources im.header file.size page address
      (im.programs.map (row im.header file.size page address)) = true) :
    ∃ rx, InsertionViews.pageView file im page im.programs.length = .ok (address,rx,true) := by
  have filterEq : (im.programs.map (row im.header file.size page address)).filter Row.rx =
      (im.programs.filter isRX).map (row im.header file.size page address) := by
    rw [List.filter_map]
    rfl
  simp only [resources,List.length_map,List.all_map,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    elected_scan,filterEq] at admitted
  obtain ⟨⟨⟨⟨⟨⟨⟨positive,pow⟩,header⟩,tableBound⟩,addr⟩,allFits⟩,scanEq⟩,selected⟩ := admitted
  have nz : address ≠ 0 := by simpa using addr.1.1
  obtain ⟨p,rxList,first⟩ : ∃ p, im.programs.filter isRX = [p] ∧
      (row im.header file.size page address p).window = true := by
    cases e : im.programs.filter isRX with
    | nil => simp [e] at selected
    | cons p ps =>
      cases ps with
      | nil => exact ⟨p,rfl,by simpa [e] using selected⟩
      | cons q qs => simp [e] at selected
  have member : p ∈ im.programs := List.mem_of_mem_filter (p:=isRX) (a:=p) (by rw [rxList]; simp)
  simp only [row,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at first
  obtain ⟨⟨⟨rx,cover⟩,link⟩,off,windowFits,width⟩ := first
  have fitsAt (q) (member : q ∈ im.programs) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp allFits q member)
  have congruence : p.address.val % page = p.offset.val % page := by
    have kind : p.kind.val = 1 := by simpa [isRX] using (Bool.and_eq_true_iff.mp rx).1
    have good := (fitsAt p member).2
    simp [loadFits,kind] at good
    tauto
  have notPh : im.programs.any (fun q => q.kind.val == 6) = false := List.any_eq_false.mpr (by
    intro q mem
    have eq : (q.kind.val == 6) = false := by simpa only [Bool.not_eq_true'] using (fitsAt q mem).1
    simp [eq])
  have fits : im.programs.all (loadFits page im.header.phoff.val) = true :=
    List.all_eq_true.mpr fun q mem => (fitsAt q mem).2
  have glibc : GlibcPHTObserver.image page 0 im = .ok address := by
    simp only [GlibcPHTObserver.image,GlibcPHTObserver.observe]
    have card : im.header.phnum.val = im.programs.length := header.2
    have bounded := tableBound.1
    rw [card] at bounded scanEq
    simp [positive,pow,header.1.1.1,header.1.1.2,header.1.2,card,notPh,fits,
      Nat.not_le_of_lt bounded,scanEq,nz,addr.1.2,Nat.not_le_of_lt addr.2]
    rfl
  let w : Window := ⟨mapStart page p,mapEnd page p-mapStart page p,mapOff page p⟩
  have windowEq : window file im page = .ok w := by
    have actual : im.programs.filter (fun q => q.kind.val == 1 && q.flags.val == 5) = [p] := rxList
    simp only [window,actual]
    simp [require,positive,congruence,windowFits,width,w]
    rfl
  have atOrigin : address = mapStart page p + (im.header.phoff.val - mapOff page p) := by
    rw [←link,linkAddress]; omega
  have inside := cover
  simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at inside
  have rowCount : im.programs.length = im.header.phnum.val := header.2.symm
  have coherent : coherentAt file im.header.phoff.val address im.programs.length w = true := by
    rw [rowCount]
    simp only [coherentAt,w,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq]
    refine ⟨⟨by omega,by rw [Nat.mul_comm]; omega,by simpa [Nat.mul_comm] using tableBound.2⟩,?_⟩
    intro j _
    congr 1
    omega
  have h := ProjectedObservation.pageView_fusion (file:=file) (image:=im) (page:=page) (rows:=im.programs.length)
  rw [ProjectedObservation.pageView] at h
  simp only [windowEq,glibc,coherent,Bind.bind,Except.bind,Pure.pure,Except.pure] at h
  cases e : InsertionViews.pageView file im page im.programs.length with
  | error msg => simp [e,Except.map] at h
  | ok triple =>
    rcases triple with ⟨a,r,b⟩
    simp [e,Except.map] at h
    exact ⟨r, by rw [h.1,h.2]⟩
end ElfDenotation.PageWindowResources
