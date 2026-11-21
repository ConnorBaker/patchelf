import ReissuePublic
open Patchelf Elf CLI ClassView I386Image OrderedAdd OrderedAddRetention
namespace Reissue

/-- Each destination is the exact input to the next ordinary command.
    The caller fixes both virtual address and byte bound for the whole chain. -/
inductive Trace (q : Span) : ByteArray → StringRefs → List ByteArray → List ByteArray → Prop where
  | done (last : readAt src q=.ok names) : Trace q src names [] []
  | step (before : readAt src q=.ok names)
      (effect : Nonempty (Witness src name out (AcceptedAdd.policy src)))
      (keep : Nonempty (Retained src out))
      (write : ∀ dest dbg path w next, IO.FS.readBinFile path w=.ok src next →
        flagFile (AcceptedAdd.args name dest) (AcceptedAdd.options dest dbg) path w=AcceptedAdd.writeOutput ⟨dest⟩ out next)
      (tail : Trace q out (prependNeededStrings [name] names) rest files) :
      Trace q src names (name::rest) (out::files)

def runAt (q : Span) (src : ByteArray) (names : StringRefs)
    (before : readAt src q=.ok names) (requests : List ByteArray) :
    Except String {files : List ByteArray // Trace q src names requests files} := do
  match requests with
  | [] => return ⟨[],.done before⟩
  | name::rest =>
    let wanted := prependNeededStrings [name] names
    let ⟨out,effect,kept,fresh,write⟩ ← publishWith src name
      (fun out => readAt out q=.ok wanted) (fun p => atSpan p q wanted)
    let ⟨files,tail⟩ ← runAt q out wanted fresh rest
    return ⟨out::files,.step before effect kept write tail⟩

/-- An external client can supply its concrete compiled address and bound. -/
def fromSpan (q : Span) (src : ByteArray) (requests : List ByteArray) :
    Except String {files : List ByteArray // ∃ names, readAt src q=.ok names ∧
      Trace q src names requests files} := do
  let ⟨names,before⟩ ← getRead (readAt src q)
  let ⟨files,steps⟩ ← runAt q src names before requests
  return ⟨files,names,before,steps⟩

/-- Elect the fixed span once from the original. Intermediate reads are
    consequences of projected writes at that same span. -/
def fromOriginal (src : ByteArray) (requests : List ByteArray) :
    Except String {files : List ByteArray // ∃ q names, base src=.ok (q,names) ∧
      Trace q src names requests files} := do
  let ⟨(q,names),elected⟩ ← getRead (base src)
  let ⟨files,trace⟩ ← runAt q src names (base_read elected) requests
  return ⟨files,q,names,elected,trace⟩
end Reissue
#print axioms Reissue.fromOriginal
