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
def f : Format := ⟨true,false⟩
def base : ByteArray := ⟨Array.replicate 64 0⟩
def s : PathIndex := ⟨⟨16,8⟩,a,4⟩
def t : PathIndex := ⟨⟨32,8⟩,b,0⟩
def coincident : PathIndex := ⟨⟨16,8⟩,c,4⟩
def picks := [(s,0),(t,4)]
def src := StoredNeeded.emit base [(s.field,StoredNeeded.encode f 8 4)]
def os : PathIndex := {s with old := 4+4*2^32}
def ot : PathIndex := ⟨⟨20,8⟩,a,4⟩
def osrc := StoredNeeded.emit base [(os.field,StoredNeeded.encode f 8 os.old)]
def result (sites : Array PathIndex) := assignPathIndices f osrc text sites os.field os.old (fun _ => true)
def checks : List (String × Bool) := [
  ("distinct-left-code",PathIndex.choose #[s,t] text s == some 0),
  ("distinct-right-code",PathIndex.choose #[s,t] text t == some 4),
  ("source-real-index-cells",f.read src 16 8 == 4 && f.read src 32 8 == 0),
  ("distinct-assignment-success",(assignPathIndices f src text #[s,t] s.field s.old (fun _ => true)).isOk),
  ("distinct-emitted-index-cells",f.read (StoredNeeded.emit src (PathIndex.words f picks)) 16 8 == 0 &&
    f.read (StoredNeeded.emit src (PathIndex.words f picks)) 32 8 == 4),
  ("coincident-compatible-success",(assignPathIndices f src text #[s,coincident] s.field s.old (fun _ => true)).isOk),
  ("coincident-incompatible-source-pools",(assignPathIndices f src text #[s,{t with field := s.field}] s.field s.old (fun _ => true)).toOption.bind (fun x => x.map Prod.snd) == none),
  ("partial-overlap-source-real-cells",f.read osrc 16 8 == os.old && f.read osrc 20 8 == ot.old),
  ("partial-overlap-increasing-order",(result #[os,ot]).isOk),
  ("partial-overlap-decreasing-order",(result #[ot,os]).isOk),
  ("partial-overlap-same-bytes", match result #[os,ot],result #[ot,os] with
    | .ok (some (a,_)),.ok (some (b,_)) => a == b
    | _,_ => false),
  ("partial-overlap-conflicting-assignments",!(result #[os,{ot with pool := b}]).isOk),
  ("changed-cell-permission-refusal",!(assignPathIndices f src text #[s,t] s.field s.old (fun _ => false)).isOk)]
end PathIndexControls
public def main : IO Unit := do
  for (name,ok) in PathIndexControls.checks do
    IO.println s!"{name}: {ok}"
    unless ok do throw (IO.userError name)
