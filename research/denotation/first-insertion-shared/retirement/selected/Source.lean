import JointWords
import FlagFile
open Editor Header Dynamic FileReading JointFile
open private E Image Image.ps Image.ss Image.dynamic Image.placementReads image programFor require
  backing effectiveRead sourcePages anchoredRow from Editor.Dynamic
set_option maxHeartbeats 1200000
namespace DirectPrefix

structure Offer (src : ByteArray) where
  writes : Writes
  changedWords : ∃ old, prefixWords src = .ok old ∧ flagWords old ≠ old
  different : emit src writes ≠ src
  published : ∀ keep page, (checkedWords src flagWords (updateFlags keep page)).isOk = false →
    noDefaultLib src keep page = .ok (emit src writes)
  succeeds : ∀ keep page, (noDefaultLib src keep page).isOk = true

/-- A preceding row with no other owner or changed subscriber.
    Re-elect both word sequences through the original windows and planned assignments. -/
def fromOriginal (src : ByteArray) : Option (Offer src) := do
  let ⟨v,input⟩ ← Wheel.acquire (image src)
  let d := Image.dynamic v
  let ps := Image.ps v
  let ss := Image.ss v
  let f := format src
  let bytes := prefixBytes f [(flags1,nodeflib)] .empty
  let n := bytes.size
  let size := d.file.len+n
  let ⟨maybe,hp0⟩ ← Wheel.acquire (programFor ps d)
  let ⟨known⟩ ← verified (maybe.isSome = true)
  let p := maybe.get known
  have hp : programFor ps d = .ok (some p) := by simpa [p] using hp0
  let ⟨phys,hphys⟩ ← Wheel.acquire (f.read src (p.base+f.physical) f.width)
  let ⟨bounds⟩ ← verified ((p.extent == d.file.len && n ≤ d.file.pos && n ≤ d.va && n ≤ phys &&
    size < f.limit && n % max 1 d.alignment == 0) = true)
  let pos := d.file.pos-n
  let va := d.va-n
  let ⟨_,back⟩ ← Wheel.acquire (backing ps {d with file := ⟨pos,size⟩, va := va})
  let ⟨space⟩ ← verified ((effectiveRead ps (sourcePages ps none) pos va size && directoryFree src pos n &&
    ss.all (fun s => !s.file.overlaps ⟨pos,n⟩ && !(Area.mk va n).overlaps ⟨s.va,s.extent⟩)) = true)
  let ⟨(mem,seen),readers⟩ ← Wheel.acquire (Image.placementReads v src)
  let ⟨free⟩ ← verified (mem.destinations.all (fun a => !a.overlaps ⟨va,n⟩) = true)
  let set := fun (program : Bool) (base : Nat) =>
    [f.putWord base (f.rowOffset program) pos, f.putWord base (f.rowAddress program) va,
     f.putWord base (f.rowSize program) size]
  let ws := [(pos,bytes),f.putWord p.base f.physical (phys-n),f.putWord p.base f.memorySize size] ++
    set true p.base ++ set false d.base
  let ⟨retained⟩ ← verified (preserves src (seen ++ (ss.toList.filter (·.kind != 8)).map (·.file)) ws = true)
  let ⟨site,hs⟩ ← Wheel.acquire (prefixSite src)
  let ⟨old,ho⟩ ← Wheel.acquire (wordsIn f (site.1.entry.file.bytes src))
  let ⟨absent⟩ ← verified ((!old.any (·.1 == flags1)) = true)
  let ⟨after,hf⟩ ← Wheel.acquire (wordsAt (View.schedule src ws))
  let ⟨requested⟩ ← verified (after = flagWords old)
  let ⟨changed⟩ ← verified (after ≠ old)
  have actual : anchoredRow v src (flags1,nodeflib) = .ok (emit src ws) := by
    dsimp only [ps,ss,f,d,ws,set,size,va,pos,n,bytes] at hp hphys bounds back space readers free retained ⊢
    simp only [anchoredRow,hp,hphys,back,readers,bind,Except.bind,require,bounds,space,free,retained,ite_true,
      pure,Except.pure]
  have original : prefixWords src = .ok old := by simpa only [prefixWords,hs,bind,Except.bind] using ho
  have final : prefixWords (emit src ws) = .ok after := by simpa only [View.schedule_eq,words_source] using hf
  have diff : emit src ws ≠ src := by
    intro h
    rw [h,original] at final
    exact changed (Except.ok.inj final).symm
  have fallback : ∀ keep page err, checkedWords src flagWords (updateFlags keep page) = .error err →
      noDefaultLib src keep page = .ok (emit src ws) := by
    intro keep page err rejected
    dsimp only [f] at ho
    unfold noDefaultLib checkedFlag
    rw [rejected]
    simp only [checkedWords,witness_ok hs,witness_ok ho,bind,Except.bind,
      require,absent,ite_true,input,pure,Except.pure,actual,witness_ok final,requested,↓reduceDIte]
    rfl
  return ⟨ws,⟨old,original,fun h => changed (requested.trans h)⟩,diff,fun keep page h => by
    cases prev : checkedWords src flagWords (updateFlags keep page) with
    | ok x => rw [prev] at h; cases h
    | error err => exact fallback keep page err prev,
    fun keep page => by
      cases prev : checkedWords src flagWords (updateFlags keep page) with
      | ok x => simp [noDefaultLib,checkedFlag,prev]; rfl
      | error err => rw [fallback keep page err prev]; rfl⟩
open CommandLaw
open private fileEdit from Main
open private parsedFlag from FlagFile

private theorem publicFlag (flag : noDefaultLib src keep none = .ok out) (changed : out ≠ src)
    (file : String) (plain : file.startsWith "-" = false) (head : Header.check src = .ok ())
    (read : ∀ d b t, readFileMode file w = .ok (d,b) t → b = src) :
    main (flagArgs file keep) w = writeMode file out w := by
  have act (d : Bool) : fileEdit src (fileCommand (some file) false none true {} d keep) =
      pure (some out) := by
    cases d <;> cases keep <;> simp [fileEdit,fileCommand,head,flag,changed,bne,IO.ofExcept,ByteArray.isEmpty]
  rw [singleCommand _ (by cases keep <;> rfl) file false true none {} keep none none (parsedFlag keep file plain)]
  exact withWrite file _ read act

/-- Original feasibility suffices for a public write with exactly the requested words, whichever winner.
    Both keep modes include failed reads, debug logging and actual file writes. -/
theorem Offer.writesFile (q : Offer src) (keep : Bool) (file : String) (plain : file.startsWith "-" = false)
    (head : Header.check src = .ok ())
    (read : ∀ d b t, readFileMode file w = .ok (d,b) t → b = src) :
    ∃ out old, main (flagArgs file keep) w = writeMode file out w ∧ prefixWords src = .ok old ∧
      prefixWords out = .ok (flagWords old) ∧ out ≠ src := by
  have ok := q.succeeds keep none
  cases win : noDefaultLib src keep none with
  | error e => rw [win] at ok; contradiction
  | ok out =>
    obtain ⟨old,before,changed⟩ := q.changedWords
    obtain ⟨xs,r,after⟩ := noDefaultLib_reads win
    rw [before] at r
    cases r
    have diff : out ≠ src := fun eq => by
      rw [eq,before] at after
      exact changed (Except.ok.inj after).symm
    exact ⟨out,old,publicFlag win diff file plain head read,before,after,diff⟩

theorem Offer.file (q : Offer src) (keep : Bool) (file : String) (plain : file.startsWith "-" = false)
    (head : Header.check src = .ok ())
    (miss : (checkedWords src flagWords (updateFlags keep none)).isOk = false)
    (read : ∀ d b t, readFileMode file w = .ok (d,b) t → b = src) :
    main (flagArgs file keep) w = writeMode file (emit src q.writes) w :=
  publicFlag (q.published keep none miss) q.different file plain head read
end DirectPrefix
