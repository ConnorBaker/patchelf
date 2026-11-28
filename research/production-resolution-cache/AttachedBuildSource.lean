import ElfTheory.CacheBuild
import ElfTheory.FirstPathSource

/-!
Replay against the common NOTE candidate with `lake env lean --run AttachedBuildSource.lean ORIGINAL BUILT`.
Use the configured upstream `tests/libbar.so` with its nonexistent RPATH directory and the result of ordinary
first BUILD. `main` also constructs the two header subscribers and independent GNU section in memory.
The general results cover row re-interpretation and the entire appended directory. The command compares
source-derived windows to every fresh read on these files. Other layouts require their directory election
and page origins to authorize the corresponding windows.

`Released.rowGrow` in `research/compact-editor/shared-path-inventory/source-capacity/retired-extents/source-publication/Mono.lean`
proves growth at a fixed origin. Below, copying wire bytes gives each unchanged row its new directory origin.
`Header.entryOf` uses `base` only to construct its final `Entry`. Interpreting the fields once and attaching
`base` after successful interpretation would make the origin change a projection. It could retire the bind
traversal for this part of `rebaseRow` and the separate `base_read` in `DedicatedDirectory.lean` used by
`at_index`. The monotone file-bound argument would still apply before reading the section name index.
That order matters to `TableTransport.entry_sim`'s independent field reader. An invalid extent has priority
over a failing name read. Physical row subscribers retain their original file areas independently.
-/
open Editor Editor.Header ResolutionNote ElfTheory

private theorem transportBind {q : Except String α} {u : α → Except String β} {v : α → Except String γ}
    {project : β → γ} (law : ∀ a x, u a = .ok x → v a = .ok (project x)) :
    ∀ x, (q >>= u) = .ok x → (q >>= v) = .ok (project x) := by
  cases q with | error _ => intro x h; cases h | ok a => exact law a

/-- Successful row fields survive copying into a new directory origin and growing the file bound. -/
theorem rebaseRow {e : Entry} {f : Format} {n m base next i : Nat} {pg : Bool} {b : ByteArray}
    (bigger : n ≤ m) (old : readEntry f n pg base b i = .ok e) :
    readEntry f m pg next b i = .ok {e with base := next} := by
  revert e
  simp only [readEntry,entryOf]
  apply transportBind; intro kind
  apply transportBind; intro p
  apply transportBind; intro width
  apply transportBind; intro va
  cases pg <;> simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  all_goals
    repeat' (apply transportBind; intro _)
    by_cases fits : p+width ≤ n
    · have wide : p+width ≤ m := Nat.le_trans fits bigger
      simp [fits,wide,bind,Except.bind,pure,Except.pure]
      all_goals split <;> intro x h <;> cases h <;> rfl
    · by_cases absent : kind = 8 <;> simp [fits,absent,bind,Except.bind,pure,Except.pure,throw]
      all_goals split <;> intro x h <;> cases h <;> rfl

/-- The last constructor assignment installs its complete rebased label and section directory at original EOF. -/
theorem appendedDirectory (src region : ByteArray) (earlier : Writes)
    (bounded : ∀ w ∈ earlier, w.1+w.2.size ≤ src.size) :
    let out := Header.emit src (earlier ++ [(src.size,region)])
    (Area.mk src.size region.size).bytes out = region ∧ out.size = src.size+region.size := by
  have noOp (bytes : ByteArray) : ByteArray.empty.copySlice 0 bytes 0 0 = bytes := by
    rw [ByteArray.copySlice_eq_append]
    simp
  have idle : Header.emit src (earlier ++ [(src.size,region),(0,ByteArray.empty)]) =
      Header.emit src (earlier ++ [(src.size,region)]) := by
    rw [show earlier ++ [(src.size,region),(0,ByteArray.empty)] = (earlier ++ [(src.size,region)]) ++ [(0,ByteArray.empty)] by simp]
    simp only [Header.emit,List.foldl_append,List.foldl_nil,List.foldl_cons]
    exact noOp _
  have known := FirstPathSource.installed src ByteArray.empty region 0 earlier (by simp) bounded
  simpa only [idle] using known.2

/-- Any reader within the installed directory sees its corresponding template subwindow. -/
theorem withinRegion {out region : ByteArray} {p lo n : Nat}
    (installed : (Area.mk p region.size).bytes out = region) (fits : lo+n ≤ region.size) :
    (Area.mk (p+lo) n).bytes out = (Area.mk lo n).bytes region := by
  change out.extract (p+lo) (p+lo+n) = region.extract lo (lo+n)
  change out.extract p (p+region.size) = region at installed
  have eq := congrArg (fun b : ByteArray => b.extract lo (lo+n)) installed
  simp only [ByteArray.extract_extract] at eq
  refine Eq.trans ?_ eq
  congr 1 <;> omega

private def check (b : Bool) (msg : String) : IO Unit := unless b do throw (IO.userError msg)

/-- These windows are computed solely from the input, the ordinary source offer and the resolver's descriptor. -/
def claims (src desc : ByteArray) (pt st : Area) (ss : Array Entry) (labels prior : Entry) (t : Tail) := Id.run do
  let f := format src
  let header : Area := ⟨0,64⟩
  let packet := encode f desc
  let oldNote := prior.file.bytes src
  let names := labels.file.bytes src ++ sectionName.push 0
  let tablePos := aligned (src.size+names.size) f.width
  let head := emit (header.bytes src) [f.putWord 0 (f.pick 32 40) tablePos, (f.pick 48 60,f.encode (ss.size+1) 2)]
  let table := emit (st.bytes src) [f.putWord (labels.base-st.pos) (f.rowOffset false) src.size,
    f.putWord (labels.base-st.pos) (f.rowSize false) names.size] ++
    registrationSection f labels.file.len t.pos t.va oldNote.size packet.size
  let pg := emit (pt.bytes src) ((t.writes.map (fun (i,b) => (i-pt.pos,b))) ++
    registrationProgram f (prior.base-pt.pos) t.pos t.va oldNote.size packet.size)
  let atOff := fun (pos : Nat) (b : ByteArray) => (Area.mk pos b.size,b)
  return [(header,head),atOff tablePos table,atOff src.size names,(pt,pg),atOff t.pos (oldNote++packet),
    atOff (t.pos+oldNote.size) packet] ++ (ss.toList.filter (·.kind==7)).map fun s => (s.file,s.file.bytes src)

private def checked (src desc : ByteArray) (out : Option ByteArray) (expect : Bool) : IO Unit := do
  let ((pt,ps),(st,ss)) ← IO.ofExcept (readDirectory src)
  let labels ← IO.ofExcept (Section.stringTable src ss)
  let some prior := ps.find? (·.kind==4) | throw (IO.userError "missing NOTE")
  let some offers := CacheBuild.offers src ps ss pt st prior (encode (format src) desc).size | throw (IO.userError "no offers")
  check ((state src).1 == some ⟨none,[]⟩ && (Removal.original? src).isSome) "invalid original"
  let [tail] := offers | throw (IO.userError "expected a single original offer")
  let windows := claims src desc pt st ss labels prior tail
  -- Check consistency of the original subscribers with the intended assignment before instantiating it.
  let stable := (ss.toList.filter (·.kind==7)).map (·.file)
  let assignments := (windows.take 6).map fun (a,b) => (a.pos,b)
  let license := preserves src stable assignments
  check (license == expect) "wrong original license"
  let formed := CacheBuild.first src desc
  check (formed.isSome == expect) "unexpected actual first decision"
  if let some given := formed then
    let actual := given.val
    check (out.all (· == actual)) "ordinary first disagrees with fixture"
    check ((state actual).1 == some ⟨some (some desc),[desc]⟩) "fresh named or mapped descriptor differs"
    check ((CacheBuild.publish actual desc).toOption == some actual) "repeat publisher changed the result"
    check (windows.all (fun (a,b) => a.bytes actual == b)) "source inputs differ from published reads"
    let reads := ((noteState actual.size).spans actual).eraseDups
    check (reads.all (fun a => windows.any (fun (g,_) => a == g)) && windows.all (fun (g,_) => reads.contains g)) "source windows differ from the ordinary reader’s spans"
    let names := labels.file.bytes src ++ sectionName.push 0
    let retained := (ss.toList.drop 1).all fun e =>
      (StringPool.lookup (labels.file.bytes src) e.nameIndex).toOption.any fun label =>
        (StringPool.lookup names e.nameIndex).toOption == some label
    check retained "old section name was unreadable or changed"
    IO.println s!"{windows.length} source inputs recover all {reads.length} reads, {ss.size-1} old labels retained, one offer, fresh file {actual.size}"
  else IO.println "original eight-byte subscriber rejects the registered relocated SHT pointer before emission"

private def overlap (src : ByteArray) (p : Nat) : IO ByteArray := do
  let f := format src
  let s ← IO.ofExcept (Section.namedEntry src ".comment".toUTF8)
  return emit src [(s.base+4,f.encode 7 4), f.putWord s.base (f.rowOffset false) p,f.putWord s.base (f.rowSize false) 8]

def main (args : List String) : IO Unit := do
  let [original,actual] := args | throw (IO.userError "orig, common first")
  let src ← IO.FS.readBinFile original
  let some names ← IO.ofExcept (CacheBuild.names src) | throw (IO.userError "no search input")
  let desc ← IO.ofExcept (ResolutionSearch.resolve (m:=Id) (fun _ => true) (fun _ => false) names)
  checked src desc (some (← IO.FS.readBinFile actual)) true
  checked (← overlap src 24) desc none true
  checked (← overlap src 40) desc none false
  let gnu ← IO.ofExcept (Section.namedEntry src ".note.gnu.build-id".toUTF8)
  let old := gnu.file.bytes src
  let changed := old.set! (old.size-1) (old[old.size-1]! ^^^ 1)
  let split := emit (src++changed) [(format src).putWord gnu.base ((format src).rowOffset false) src.size]
  checked split desc none true
  IO.println "original GNU section and PT_NOTE now differ at their last byte, and their distinct consumers both survive"
