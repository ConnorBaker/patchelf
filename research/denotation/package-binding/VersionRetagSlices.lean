import Batteries.Tactic.OpenPrivate
import Editor.Dynamic
import Editor.Window
open Editor Header Dynamic
open private Image Reference image imageAt VersionGoal VersionRule versionAccepts VersionChoice VersionChoice.mk VersionChoice.out
  checkedVersion versionRuns from Editor.Dynamic

namespace VersionRetagSource
/-- Predict the actual version certificate on the original input and proposed writes. -/
theorem sufficient (src : ByteArray) (writes : Writes) (v fresh : Image) (refs : List Reference)
    (keep : List Area) (law : VersionRule src v refs before goal)
    (geometry : imageAt (View.schedule src writes) = .ok fresh)
    (covered : versionAccepts src (View.schedule src writes) fresh keep goal) :
    ∃ choice, checkedVersion src (emit src writes) v refs keep before goal law = .ok choice ∧
      VersionChoice.out choice = emit src writes := by
  have hg : image (emit src writes) = .ok fresh := by simpa only [View.schedule_eq] using geometry
  have hp : versionAccepts src (emit src writes) fresh keep goal := by simpa only [View.schedule_eq] using covered
  refine ⟨VersionChoice.mk _ fresh goal hg hp law,?_,rfl⟩
  simp only [checkedVersion,witness_ok hg,hp,dite_true,bind,Except.bind,pure,Except.pure]

private def cell (flags fileSize memSize address : Nat) (main : Bool) : Option (Option Nat) :=
  match versionRuns #[⟨0,1,⟨0,fileSize⟩,0,memSize,flags,4096,0⟩] main 4096 address 1 4095 with
  | [(_, .inl p)] => some (some p)
  | [(_, .inr (some _))] => some none
  | _ => none

#guard cell 6 9 16 8 false == some (some 8) && cell 6 9 16 9 false == some none
#guard cell 6 9 16 9 true == some none && cell 4 9 16 9 true == some (some 9)
#guard cell 4 9 16 9 false == some none && cell 6 9 16 16 false == some (some 16)
#guard cell 6 9 16 16 true == some none && cell 4 9 16 4096 false == none
#guard cell 4 4096 4096 4095 false == some none && cell 0 9 16 1 false == none
end VersionRetagSource

-- Frozen pointwise classifier from version-retag-pointwise.patch.
private inductive VersionOrigin where
  | file (pos : Nat) | zero | fault

/-- Glibc clears a partial DSO page through allocend. Linux's main-image padzero
    clears the writable tail to the page boundary and can leave a read-only tail. -/
private def versionOrigin (ps : Array Entry) (main : Bool) (q va size : Nat) : VersionOrigin := Id.run do
  let some p := Header.pageOwner ps q va | return .fault
  let endFile := p.va+p.file.len
  let filePage := va/q < (endFile+q-1)/q
  let anonymous := p.file.len < p.extent && !filePage
  if p.file.len > p.extent || (p.info &&& 4 == 0 && !(main && (anonymous || p.file.len == 0))) then return .fault
  if (main && p.file.len == 0) || anonymous || (p.file.len < p.extent && endFile ≤ va &&
      (if main then p.info &&& 2 != 0 else va < p.va+p.extent)) then return .zero
  let pos := p.file.pos/q*q + (va-p.va/q*q)
  if pos < size then return .file pos
  return if pos/q*q < size then .zero else .fault


private def agrees (ps : Array Entry) (main : Bool) (q va len size : Nat) : Bool := Id.run do
  let mut i := 0
  for (a,p) in versionRuns ps main q va len size do
    if i != a.pos then return false
    for j in [:a.len] do
      let observed := match versionOrigin ps main q (va+i+j) size with
        | .file pos => Sum.inl pos
        | .zero => .inr (some (0 : UInt8))
        | .fault => .inr none
      if p.elim (fun o => .inl (o+j)) Sum.inr != observed then return false
    i := i+a.len
  return i == len

def main : IO Unit := do
  let mut n := 0
  for q in [4,8,4096,65536] do
    let load := fun pos va file mem flags => Entry.mk 0 1 ⟨pos,file⟩ va mem flags q 0
    for flags in [0,2,4,6] do
      let x := load 1 (q+1) (q-1) (2*q+1) flags
      let y := load (2*q-1) (2*q-1) 2 5 flags
      let z := load (3*q) (2*q) 0 (q+2) flags
      let invalid := load 0 0 (q+2) q flags
      for ps in [#[],#[x],#[y],#[z],#[x,y],#[y,x],#[x,z],#[z,x],#[invalid,x]] do
       for main in [true,false] do
        for start in [0,q-2,q,q+1,2*q-2,2*q,3*q-2,4*q] do
         for size in [0,1,q-1,q,q+1,2*q-1,2*q,2*q+1,3*q+3] do
          for len in [0,1,2,5,11] do
            n := n+1
            unless agrees ps main q start len size do
              throw (IO.userError s!"disagreement: {main}, {q}, {start}, {len}, {size}")
  IO.println s!"{n} addressed windows"

