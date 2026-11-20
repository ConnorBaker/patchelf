module
import all Patchelf.Elf.PathIndexAssignments
import all Patchelf.Elf.StoredNeeded
import all Patchelf.Elf.ClassView
import all Patchelf.Elf.ClassPlacement
import all Patchelf.Elf.Basic
open Patchelf.Elf Patchelf.Elf.ClassView
namespace PathIndexControls
def text := "foo".toUTF8
def a : StringTable := ⟨"foo\x00bar\x00".toUTF8⟩
def b : StringTable := ⟨"bar\x00foo\x00".toUTF8⟩
def c : StringTable := ⟨"foo\x00baz\x00".toUTF8⟩
def f : Format := ⟨false,false⟩
def base : ByteArray := ⟨Array.replicate 64 0⟩
def s : PathIndex := ⟨⟨16,4⟩,a,4⟩
def t : PathIndex := ⟨⟨32,4⟩,b,0⟩
def coincident : PathIndex := ⟨⟨16,4⟩,c,4⟩
def picks := [(s,0),(t,4)]
def src := StoredNeeded.emit base [(s.field,StoredNeeded.encode f 4 4)]
def os : PathIndex := {s with old := 4+4*2^16}
def ot : PathIndex := ⟨⟨18,4⟩,a,4⟩
def osrc := StoredNeeded.emit base [(os.field,StoredNeeded.encode f 4 os.old)]
def result (sites : Array PathIndex) := assignPathIndices f osrc text sites os.field os.old (fun _ => true)
def fixedTags (tag : Nat) : StoredNeeded.Words := [(⟨12,4⟩,StoredNeeded.encode f 4 tag),(⟨28,4⟩,StoredNeeded.encode f 4 tag)]
def modeResult (tag : Nat) := assignPathIndices f src text #[s,t] s.field s.old (fun _ => true) (fixedTags tag)
def modeCells (tag : Nat) : Bool := match modeResult tag with
  | .ok (some (out,_)) => f.read out 12 4 == tag && f.read out 28 4 == tag && f.read out 16 4 == 0 && f.read out 32 4 == 4
  | _ => false
def aliasPool : StringTable := ⟨(ByteArray.mk (Array.replicate 29 0)) ++ text.push 0⟩
def aliasSite : PathIndex := ⟨⟨16,4⟩,aliasPool,0⟩
def checks : List (String × Bool) := [
  ("distinct-left-code",PathIndex.choose #[s,t] text s == some 0),
  ("distinct-right-code",PathIndex.choose #[s,t] text t == some 4),
  ("source-real-index-cells",f.read src 16 4 == 4 && f.read src 32 4 == 0),
  ("distinct-assignment-success",(assignPathIndices f src text #[s,t] s.field s.old (fun _ => true)).isOk),
  ("distinct-emitted-index-cells",f.read (StoredNeeded.emit src (PathIndex.words f picks)) 16 4 == 0 &&
    f.read (StoredNeeded.emit src (PathIndex.words f picks)) 32 4 == 4),
  ("coincident-compatible-success",(assignPathIndices f src text #[s,coincident] s.field s.old (fun _ => true)).isOk),
  ("coincident-incompatible-source-pools",(assignPathIndices f src text #[s,{t with field := s.field}] s.field s.old (fun _ => true)).toOption.bind (fun x => x.map Prod.snd) == none),
  ("partial-overlap-source-real-cells",f.read osrc 16 4 == os.old && f.read osrc 18 4 == ot.old),
  ("partial-overlap-increasing-order",(result #[os,ot]).isOk),
  ("partial-overlap-decreasing-order",(result #[ot,os]).isOk),
  ("partial-overlap-same-bytes", match result #[os,ot],result #[ot,os] with
    | .ok (some (a,_)),.ok (some (b,_)) => a == b
    | _,_ => false),
  ("partial-overlap-conflicting-assignments",!(result #[os,{ot with pool := b}]).isOk),
  ("fixed-tag15-and-zero-index",modeCells 15),
  ("fixed-tag29-and-zero-index",modeCells 29),
  ("fixed-tag15-index-alias-refusal",!(assignPathIndices f src text #[s] s.field s.old (fun _ => true) [(s.field,StoredNeeded.encode f 4 15)]).isOk),
  ("fixed-tag29-index-alias-refusal",!(assignPathIndices f src text #[s] s.field s.old (fun _ => true) [(s.field,StoredNeeded.encode f 4 29)]).isOk),
  ("fixed-tag29-index29-equal-alias",(assignPathIndices f base text #[aliasSite] aliasSite.field 0 (fun _ => true) [(aliasSite.field,StoredNeeded.encode f 4 29)]).isOk),
  ("source-frame-changed-tag-refusal",!(assignPathIndices f src text #[s,t] s.field s.old (fun _ => true) (fixedTags 29) [⟨12,1⟩]).isOk),
  ("source-frame-adjacent-unchanged-accept",(assignPathIndices f src text #[s,t] s.field s.old (fun _ => true) (fixedTags 29) [⟨20,1⟩]).isOk),
  ("source-frame-equal-tag-alias-accept",(assignPathIndices f (StoredNeeded.emit src [(⟨12,4⟩,StoredNeeded.encode f 4 29)]) text #[s,t] s.field s.old (fun _ => true) (fixedTags 29) [⟨12,1⟩]).isOk),
  ("source-frame-equal-zero-index-alias",(assignPathIndices f base text #[{s with old := 0}] s.field 0 (fun _ => true) [] [⟨16,1⟩]).isOk),
  ("changed-cell-permission-refusal",!(assignPathIndices f src text #[s,t] s.field s.old (fun _ => false)).isOk)]
end PathIndexControls
public def main : IO Unit := do
  for (name,ok) in PathIndexControls.checks do
    IO.println s!"{name}: {ok}"
    unless ok do throw (IO.userError name)
