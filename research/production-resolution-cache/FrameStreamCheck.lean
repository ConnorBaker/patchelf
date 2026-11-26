import FrameStream
import OccurrenceErase

open Editor.Header Editor.ResolutionNote

private def record (f : Format) (a : Nat) (name desc : ByteArray) (t : Nat) : ByteArray := Id.run do
  let mut b := f.encode name.size 4 ++ f.encode desc.size 4 ++ f.encode t 4 ++ name
  b := b ++ ⟨Array.replicate (aligned b.size a-b.size) 0xa5⟩ ++ desc
  return b ++ ⟨Array.replicate (aligned b.size a-b.size) 0x5a⟩

private def differential : IO Unit := do
  let mut cases := 0
  for wide in [false,true] do
    for big in [false,true] do
      let f : Format := ⟨wide,big⟩
      let d := "AB".toUTF8
      let other := "xyz".toUTF8
      for a in [0,1,3,4,5,7,8,16,32] do
        let make := record f (max a 4)
        let hit := make owner d noteType
        let foreign := make "Nope!".toUTF8 other noteType
        let wrong := make owner .empty 9
        let bad := f.encode 0 4 ++ f.encode 65535 4 ++ f.encode 0 4
        let parts := [hit,foreign,wrong,hit++hit,foreign++hit,hit++foreign,
          wrong++hit++foreign,foreign++hit++wrong,hit++bad++foreign,
          foreign++bad++hit,hit++⟨#[0x72]⟩,encode f d]
        for part in parts do
          for n in [:part.size+1] do
            let b := part.extract 0 n
            for named in [false,true] do
              let old := scan f b a named
              let new := FrameStream.scan f b a named
              unless old == new do throw (IO.userError s!"scan mismatch {wide} {big} {a} {n} {named}")
              for request in [ByteArray.empty,d,other] do
                unless OccurrenceErase.remove f b a request named == FrameStream.erase f b a request named do
                  throw (IO.userError s!"erase mismatch {wide} {big} {a} {n} {named}")
              cases := cases+1
  IO.println s!"{cases} scan/cursor comparisons, {3*cases} erasures"

private def times (update : Bool) (n trials : Nat) : IO Unit := do
  let f : Format := ⟨true,false⟩
  let d := "AB".toUTF8
  let foreign := record f 4 "Nope!".toUTF8 d noteType
  let hit := encode f d
  let bs := (List.replicate n foreign).foldl (· ++ ·) hit
  let start ← IO.monoMsNow
  let mut sum := 0
  for i in [:trials] do
    let b := bs.push i.toUInt8
    let x := (if update then FrameStream.scan else scan) f b 4
    let erased := (if update then FrameStream.erase else OccurrenceErase.remove) f b 4 d
    sum := sum+x.2+((erased.join.map ByteArray.size).getD 0)
  IO.println s!"{update} {n} foreign, {trials} scan+erase pairs, checksum {sum}, {(← IO.monoMsNow)-start} ms"

def main (args : List String) : IO Unit :=
  match args with
  | ["bench",variant,n,trials] => times (variant == "new") n.toNat! trials.toNat!
  | _ => differential
