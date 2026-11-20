import ProgramPayloads
import FilledWindow
import Certify
open Patchelf.Elf Encoder FileTrailer ClassView StoredNeeded
namespace FixedOrigin.Version
def ensure (P : Prop) [Decidable P] (why : String) : Except String (PLift P) :=
  if h : P then .ok ⟨h⟩ else .error why

structure Output (dst : ByteArray) where
  size : Nat
  bound : dst.size = size
  window : (s : Span) → Except String {b // s.bytes dst = b}

def encoded (t : ElfFile) : Output (encodeBody t) :=
  ⟨encodedFileSize t,encodeBody_size_eq t,fun s =>
    .ok ⟨_,Payload.plannedWindow_eq t s.pos (s.pos+s.len)⟩⟩

def filled (src : ByteArray) (t : ElfFile) (p n : Nat)
    (hs : p+n ≤ src.size) (hd : p+n ≤ encodedFileSize t) :
    Output (src.copySlice p (encodeBody t) p n) := by
  have he : p+n ≤ (encodeBody t).size := by simpa only [encodeBody_size_eq] using hd
  exact ⟨_,(fill_size hs he).trans (encodeBody_size_eq t), fun s => do
    let ⟨room⟩ ← ensure (s.pos+s.len ≤ encodedFileSize t) "version read beyond planned output"
    let ⟨clear⟩ ← ensure (Separate p n s.pos s.len) "version read overlaps restored region"
    return ⟨_,(fill_window hs he (by simpa only [encodeBody_size_eq] using room) clear).trans
      (Payload.plannedWindow_eq t _ _)⟩⟩

def Output.common (q : Output dst) (src : ByteArray) (old new : View)
    (a b : PathNameRole) (va n : Nat) :
    Except String {raw // old.runtimeBytes (some a.layers) src va n = .ok raw ∧
      new.runtimeBytes (some b.layers) dst va n = .ok raw} := do
  let ⟨raw,read⟩ ← marked (old.runtimeBytes (some a.layers) src va n)
  match h : pageOrigin b.layers ⟨va,n⟩ with
  | none => throw "split mapped version read"
  | some off =>
    let ⟨fit⟩ ← ensure (off+n ≤ q.size) "unbacked projected version read"
    let ⟨bytes,seen⟩ ← q.window ⟨off,n⟩
    let ⟨kept⟩ ← ensure (bytes = raw) "changed mapped version data"
    have root : new.runtimeOrigin (some b.layers) dst va n = .ok ⟨off,n⟩ := by
      simp [View.runtimeOrigin,h,q.bound,fit,need,pure,Except.pure,bind,Except.bind]
    return ⟨raw,read,by simp [View.runtimeBytes,root,seen,kept,pure,Except.pure]⟩

#print axioms Output.common
end FixedOrigin.Version
