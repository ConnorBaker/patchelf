import PathSet
open Patchelf.Elf Patchelf.Elf.ClassView OrderedPathSet
namespace OrderedPathSet.Cases

private def pool : ByteArray := "keep".toUTF8.push 0 ++ "early".toUTF8.push 0 ++ "old".toUTF8.push 0
private def observe (rows : Array (Nat × Nat)) : PathStrings :=
  rows.map fun (t,i) => (t,(StringTable.mk pool).lookup i)
private def edit (rows : Array (Nat × Nat)) (extra : Array Nat) (raw : String) (force := false) :=
  setRows (observe rows) rows (sharesEnd pool (rows.map Prod.snd ++ extra)) raw.toUTF8 force
private def names (xs : Array (Nat × String)) : Option PathStrings :=
  some (xs.map fun (t,s) => (t,some s.toUTF8))

private def both := #[(15,0),(29,11)]
#guard (edit both #[] "x").toOption == names #[(15,"keep"),(29,"x")]
#guard (edit both #[12] "x").toOption == names #[(15,"x"),(29,"x")]
#guard (edit both #[14] "x").toOption == names #[(15,"x"),(29,"x")]
#guard (edit both #[10] "x").toOption == names #[(15,"keep"),(29,"x")]
#guard (edit both.reverse #[12] "x").toOption == names #[(29,"x"),(15,"x")]
#guard (edit both.reverse #[] "x").toOption == names #[(29,"x"),(15,"keep")]
#guard (edit both #[] "longer").toOption == names #[(15,"longer"),(29,"longer")]
#guard (edit both #[12] "" true).toOption == names #[(15,"keep"),(15,"")]
#guard (edit both #[] "old" true).toOption == names #[(15,"keep"),(15,"old")]
#guard (edit #[] #[] "").toOption == names #[]
#guard (edit #[(1,0)] #[] "x").toOption == names #[(29,"x"),(1,"keep")]
#guard (edit #[(1,0)] #[] "x" true).toOption == names #[(15,"x"),(1,"keep")]
#guard (edit #[(15,0),(15,5),(29,11)] #[12] "x").toOption == names #[(15,"keep"),(15,"x"),(29,"x")]

private def three (extra : Array Nat) : Except String PathStrings := do
  let rows := #[(29,5),(29,11),(15,0)]
  let share := sharesEnd pool (rows.map Prod.snd ++ extra)
  let a ← setRows (observe rows) rows share "old".toUTF8 true
  -- The first operation changed only a tag. Indices and pool bytes still describe its output.
  let b ← setRows a rows share "x".toUTF8 false
  -- Equal text returns before either the index or the sharing callback is consulted.
  setRows b #[] (fun _ => throw "unexpected sharing read") "x".toUTF8 true

#guard (sharesEnd pool #[5,11,0] 14).toOption == some false
#guard (sharesEnd pool #[5,11,0,6] 14).toOption == some false
#guard (three #[]).toOption == names #[(15,"x"),(15,"old"),(15,"keep")]
#guard (three #[6]).toOption == names #[(15,"x"),(15,"old"),(15,"x")]

-- A repeated whole-string reference contributes twice. Distinct NULs remain distinct.
#guard (sharesEnd pool #[11,11] 14).toOption == some true
#guard (sharesEnd pool #[5,11] 14).toOption == some false
#guard (sharesEnd pool #[11,11] 13).toOption == none
-- In 912's actual roleGoal the monadic sharing read can fail even when a long path forces growth.
#guard (setRows (observe both) both (fun _ => throw "bad table") "longer".toUTF8 false).toOption == none

-- Exact ordered path spellings of the three-command package. Both pools hold
-- two copies of "libdemo.so" and two of "old"; only the first RUNPATH index differs.
private def package (first : Nat) : Except String PathStrings := do
  let strings := "libdemo.so".toUTF8.push 0 ++ "libdemo.so".toUTF8.push 0 ++
    "old".toUTF8.push 0 ++ "old".toUTF8.push 0
  let rows := #[(1,0),(29,first),(15,22),(29,26)]
  let refs := rows.map fun (t,i) => (t,(StringTable.mk strings).lookup i)
  let share := sharesEnd strings (rows.map Prod.snd)
  let retag ← setRows refs rows share "old".toUTF8 true
  let set ← setRows retag rows share "x".toUTF8 false
  setRows set #[] (fun _ => throw "unexpected read") "x".toUTF8 true
#guard (package 11).toOption == names #[(1,"libdemo.so"),(15,"x"),(15,"old"),(15,"old")]
#guard (package 0).toOption == names #[(1,"libdemo.so"),(15,"x"),(15,"old"),(15,"x")]

end OrderedPathSet.Cases
