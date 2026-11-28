import Editor.Dynamic
import Init.Data.BitVec.Lemmas

namespace DebugCompare
open Editor Editor.Header Editor.Dynamic

abbrev Words := List WordRow
abbrev Tape := Nat × Words

def located (src : ByteArray) : Except String Tape := do
  let (s,_) ← prefixSite src
  return (s.entry.va, ← wordsIn (format src) (s.entry.file.bytes src))

theorem raw (src : ByteArray) : Prod.snd <$> located src = prefixWords src := by
  simp only [located,prefixWords]
  cases h : prefixSite src with
  | error => rfl
  | ok x =>
    rcases x with ⟨s,t⟩
    simp only [bind,Except.bind]
    cases wordsIn (format src) (s.entry.file.bytes src) <;> rfl

def cell (base i : Nat) : BitVec 32 := .ofNat _ (base+8*i)

def rowAt (base fresh : Nat) (i : Nat) (p : WordRow) : WordRow :=
  if p.1 == 0x70000035 then
    (p.1,(cell base i + BitVec.ofNat 32 p.2 - cell fresh (i+1)).toNat)
  else p

theorem displacement (base fresh i : Nat) (old new : BitVec 32) :
    cell fresh (i+1) + new = cell base i + old ↔ new = cell base i + old - cell fresh (i+1) := by
  rw [BitVec.eq_sub_iff_add_eq,BitVec.add_comm (cell fresh (i+1)) new]

def ordinary (rows : Words) :=
  rows.any (·.1 == 21) || !(rows.any (·.1 == 0x70000035))

def eligible (src : ByteArray) (rows : Words) :=
  ((format src).read src 18 2).toOption == some 8 && Linkage.o32 src (rows.map Prod.fst)

def expected (src out : ByteArray) (before after : Tape) : Option Words :=
  if ordinary before.2 then some (debugWords before.2)
  else if eligible src before.2 && eligible out after.2 then
    some ((21,0) :: before.2.mapIdx (rowAt before.1 after.1))
  else none

def post (src out : ByteArray) : Except String Bool := do
  let a ← located src
  let b ← located out
  return expected src out a b == some b.2

/-- Every ordinary original also has exactly the prior complete ordered-word criterion on any output. -/
theorem same_on_raw (before : located src = .ok a) (after : located out = .ok b)
    (original : ordinary a.2) :
    post src out = .ok ((debugWords a.2 == b.2)) := by
  simp [post,before,after,expected,original,bind,Except.bind,pure,Except.pure]

/-- A single acquired source and a single freshly acquired destination for either numerical operation. -/
def checked (src : ByteArray) (write : NumericWriter) (want : Tape → ByteArray → Tape → Option Words) :
    Except String ByteArray := do
  let (s,t) ← prefixSite src
  let old ← wordsIn (format src) (s.entry.file.bytes src)
  let out ← write src t.2 s.table.2 s.entry old
  let fresh ← located out
  if want (s.entry.va,old) out fresh == some fresh.2 then return out
  else throw "emitted DYNAMIC words differ"

def trial (src : ByteArray) (keep := false) (page : Option Nat := none) :=
  checked src (fun b ps ss dyn old => if old.any (·.1 == 21) then pure b else
      firstNumeric (21,0) keep page b ps ss dyn old) fun a out b => expected src out a b

private theorem witness_error {q : Except String α} (h : q = .error e) : witness q = .error e := by cases h; rfl

/-- FLAGS and raw DEBUG specialize the common checker to the original ordered raw equality,
    including errors from both elections and the writer. -/
theorem raw_checked (src : ByteArray) (want : Words → Words) (write : NumericWriter) :
    checked src write (fun a _ _ => some (want a.2)) = Subtype.val <$> checkedWords src want write := by
  cases input : prefixSite src with
  | error e => simp [checked,checkedWords,input,witness_error input,bind,Except.bind]; rfl
  | ok st =>
    rcases st with ⟨s,t⟩
    cases old : wordsIn (format src) (s.entry.file.bytes src) with
    | error e => simp [checked,checkedWords,input,witness_ok input,old,witness_error old,bind,Except.bind]; rfl
    | ok ws =>
      cases written : write src t.2 s.table.2 s.entry ws with
      | error e => simp [checked,checkedWords,input,witness_ok input,old,witness_ok old,written,bind,Except.bind]; rfl
      | ok out =>
        cases fresh : located out with
        | error e =>
          have h := (raw out).symm
          rw [fresh] at h
          change prefixWords out = .error e at h
          simp [checked,checkedWords,input,witness_ok input,old,witness_ok old,written,witness_error h,fresh,bind,Except.bind]; rfl
        | ok b =>
          have h := (raw out).symm
          rw [fresh] at h
          change prefixWords out = .ok b.2 at h
          by_cases eq : b.2 = want ws
          · simp [checked,checkedWords,input,witness_ok input,old,witness_ok old,written,witness_ok h,fresh,eq,bind,Except.bind] <;> rfl
          · simp [checked,checkedWords,input,witness_ok input,old,witness_ok old,written,witness_ok h,fresh,eq,Ne.symm eq,bind,Except.bind] <;> rfl

end DebugCompare

/-- Read two complete files through the ordinary named/program election. -/
def main : List String → IO Unit
  | [source,result] => do
    let src ← IO.FS.readBinFile source
    let out ← IO.FS.readBinFile result
    let old := Editor.Dynamic.prefixWords src
    let fresh := Editor.Dynamic.prefixWords out
    let accepted := (old.toOption.map Editor.Dynamic.debugWords).any (some · == fresh.toOption)
    IO.println s!"raw={accepted}, transported={repr (DebugCompare.post src out)}"
  | _ => throw (IO.userError "expected ORIGINAL and PUBLICATION")
