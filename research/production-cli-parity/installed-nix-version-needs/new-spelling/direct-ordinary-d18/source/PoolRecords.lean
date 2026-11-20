import AuxiliaryFoldEq
import FreshPool
open Patchelf.Elf ClassView StoredNeeded MappedRequirements CountedTraversal
namespace VersionSupport.PoolRecords
set_option maxRecDepth 2048
/-- Monotonicity at previously successful references only. Appending bytes
can make previously invalid indices resolve, which must remain permissible. -/
abbrev Extends (old next : StringTable) := ∀ i name, old.lookup i = some name → next.lookup i = some name

theorem appends (pool : StringTable) (text : ByteArray) : Extends pool (pool.appendPathBytes text).toTable :=
  fun _ _ read => Patchelf.Research.FreshPath.append_old pool text read

def pair (pool : StringTable) : Site := ⟨true,⟨0,4⟩,pool,pool⟩

theorem auxiliary_ok (le : ∀ name, old.lookup (f.read raw 8 4) = some name → new.lookup (f.read raw 8 4) = some name) (hs : auxiliaryAt f (pair old) raw last = .ok result) :
    auxiliaryAt f (pair new) raw last = .ok result := by
  cases h : old.lookup (f.read raw 8 4) with
  | none => simp [auxiliaryAt,pair,Site.names,h] at hs
  | some name =>
    have equal : (pair new).names (f.read raw 8 4) = (pair old).names (f.read raw 8 4) := by
      simp [Site.names,pair,h,le _ h]
    unfold auxiliaryAt at hs ⊢
    simpa only [equal] using hs

/-- The two ELF views can elect wholly different backing and virtual origins. -/
structure Image where
  view : View
  bytes : ByteArray
  pages : List LoadPages
  pool : StringTable
  base : Nat

def Image.read (a : Image) (va n : Nat) := a.view.runtimeBytes (some a.pages) a.bytes va n
def translate (a b : Image) (va : Nat) := b.base+(va-a.base)
def move (a b : Image) (s : Span) : Span := ⟨translate a b s.pos,s.len⟩
def Backed (a b : Image) (s : Span) := a.base ≤ s.pos ∧
    (translate a b s.pos)%4 = 0 ∧ translate a b s.pos+16 ≤ 256^b.view.format.word ∧
    b.read (translate a b s.pos) 16 = a.read s.pos 16

def NamesAt (a b : Image) (va field : Nat) := ∀ raw, a.read va 16 = .ok raw →
  ∀ name, a.pool.lookup (a.view.format.read raw field 4) = some name →
    b.pool.lookup (a.view.format.read raw field 4) = some name

def Image.aux (a : Image) (va n : Nat) := auxiliaryValues a.view a.bytes a.pages a.pool va n

theorem aux_ok (a b : Image) (fmt : b.view.format = a.view.format)
    {start k : Nat} {cells : List (Nat × Auxiliary)} {reads : List Span} (seen : a.aux start k = .ok (cells,reads))
    (frame : ∀ span ∈ reads, Backed a b span ∧ NamesAt a b span.pos 8) :
    b.aux (translate a b start) k = .ok (cells,reads.map (move a b)) := by
  induction k generalizing start cells reads with
  | zero =>
    simp only [Image.aux,auxiliaryValues_eq_reference,reference] at seen ⊢
    cases seen; rfl
  | succ n ih =>
    simp only [Image.aux,auxiliaryValues_succ] at seen ⊢
    by_cases safe : (start%4 == 0 && start+16 ≤ 256^a.view.format.word) = true
    · cases hr : a.read start 16 with
      | error e => simp [Image.read] at hr; simp [safe,hr,need,bind,Except.bind,pure,Except.pure] at seen
      | ok bytes =>
        change a.view.runtimeBytes _ _ _ _ = .ok bytes at hr
        cases value : auxiliaryAt a.view.format (pair a.pool) bytes (n == 0) with
        | error e =>
          unfold pair at value
          simp [safe,hr,value,need,bind,Except.bind,pure,Except.pure] at seen
        | ok result =>
          obtain ⟨cell,next⟩ := result
          have acquired := value
          unfold pair at value
          cases tail : a.aux (start+next) n with
          | error e =>
            unfold Image.aux at tail
            simp [safe,hr,value,tail,need,bind,Except.bind,pure,Except.pure] at seen
          | ok result =>
            obtain ⟨cs,rs⟩ := result
            have keep := tail
            unfold Image.aux at tail
            simp [safe,hr,value,tail,need,bind,Except.bind,pure,Except.pure] at seen
            obtain ⟨rfl,rfl⟩ := seen.symm
            obtain ⟨⟨lo,aligned,fits,mapped⟩,names⟩ := frame ⟨start,16⟩ (by simp)
            have target := mapped.trans hr
            have trueAux := auxiliary_ok (names bytes hr) acquired
            have rest := ih keep (fun s hs => frame s (by simp [hs]))
            unfold Image.aux at rest
            change b.view.runtimeBytes _ _ (translate a b start) 16 = .ok bytes at target
            change (translate a b start)%4 = 0 at aligned
            change translate a b start+16 ≤ 256^b.view.format.word at fits
            have step : translate a b (start+next) = translate a b start+next := by
              change a.base ≤ start at lo
              unfold translate; omega
            rw [step] at rest
            unfold pair at trueAux
            simp only [fmt] at trueAux ⊢
            simp [aligned,fmt ▸ fits,target,trueAux,rest,need,bind,Except.bind,pure,Except.pure,move]
    · simp [safe,need,bind,Except.bind] at seen
end VersionSupport.PoolRecords
#print axioms VersionSupport.PoolRecords.aux_ok
