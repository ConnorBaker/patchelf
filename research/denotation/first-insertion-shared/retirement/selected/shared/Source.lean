import JointWords
import FlagFile
open Editor Header Dynamic FileReading JointFile
open private image prefixSpace PrefixSpace.writes PrefixSpace.fits PrefixSpace.retained require anchoredRow from Editor.Dynamic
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
  let ⟨q,hq⟩ ← Wheel.acquire (prefixSpace v src (flags1,nodeflib))
  let ⟨fits⟩ ← verified (PrefixSpace.fits q = true)
  let ⟨retained⟩ ← verified (PrefixSpace.retained q = true)
  let ws := PrefixSpace.writes q
  let ⟨site,hs⟩ ← Wheel.acquire (prefixSite src)
  let ⟨old,ho⟩ ← Wheel.acquire (wordsIn (format src) (site.1.entry.file.bytes src))
  let ⟨absent⟩ ← verified ((!old.any (·.1 == flags1)) = true)
  let ⟨after,hf⟩ ← Wheel.acquire (wordsAt (View.schedule src ws))
  let ⟨requested⟩ ← verified (after = flagWords old)
  let ⟨changed⟩ ← verified (after ≠ old)
  have actual : anchoredRow v src (flags1,nodeflib) = .ok (emit src ws) := by
    simp only [anchoredRow,hq,bind,Except.bind,require,fits,retained,Bool.and_self,ite_true,pure,Except.pure,ws]
  have original : prefixWords src = .ok old := by simpa only [prefixWords,hs,bind,Except.bind] using ho
  have final : prefixWords (emit src ws) = .ok after := by simpa only [View.schedule_eq,words_source] using hf
  have diff : emit src ws ≠ src := by
    intro h
    rw [h,original] at final
    exact changed (Except.ok.inj final).symm
  have fallback : ∀ keep page err, checkedWords src flagWords (updateFlags keep page) = .error err →
      noDefaultLib src keep page = .ok (emit src ws) := by
    intro keep page err rejected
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
