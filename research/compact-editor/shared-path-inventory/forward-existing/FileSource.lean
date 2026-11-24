import OrdinarySource
open Editor Header Dynamic FileReading CommandLaw
open private Image Image.pool Reference Reference.toOperand Operand.role Operand.index Operand.width Role.isPath from Editor.Dynamic
open private fileEdit options from Main
open private parsed from Public

namespace PathSource

def Publication (src out : ByteArray) (text : String) : Prop := ∀ (file : String) w env wr,
  file.startsWith "-" = false → (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env →
  Editor.SearchPath.readFile file env = .ok src wr →
  mainBytes ((Fit.argv false file text).map String.toUTF8) w = writeResult file out wr

private theorem file {src out old : ByteArray} (text : String) (ns : Names)
    (head : Header.check src = .ok ()) (names : pathNames? src true = .ok (some ns))
    (prior : ns.lookup 29 = some old)
    (single : (ns.filterMap fun x => if x.1 == 29 then some x.2 else none) = [old])
    (legacy : (ns.filterMap fun x => if x.1 == 15 then some x.2 else none) = [])
    (diff : old ≠ text.toUTF8) (literal : text.startsWith "@" = false) (cache : cacheMarker src = false)
    (edit : assignPath src text.toUTF8 false none = .ok out) (changed : out ≠ src)
    (printed : printPath? out = .ok (some text.toUTF8)) : Publication src out text := by
  intro file w env wr plain quiet read
  have act : fileEdit src (fileCommand (some file) false none false {} false false none (some text.toByteArray)) =
      pure (some out) := by
    change old ≠ text.toByteArray at diff
    change assignPath src text.toByteArray false none = .ok out at edit
    change printPath? out = .ok (some text.toByteArray) at printed
    have s29 : ns.filterMap (fun x => if x.1 = 29 then some x.2 else none) = [old] := by simpa using single
    have s15 : ns.filterMap (fun x => if x.1 = 15 then some x.2 else none) = [] := by simpa using legacy
    simp [s29,s15,fileEdit,fileCommand,head,names,prior,cache,diff,edit,changed,printed,ResolutionCache.edit,
      IO.ofExcept,bne,show ByteArray.empty.isEmpty = true from rfl]
  rw [mainBytes_text,singleCommand _ rfl file false false none {} false none (some text.toByteArray)
    (parsed false file text plain literal)]
  exact (atRead _ (readFileMode_quiet quiet read)).trans (publishWrite _ (by rw [act];rfl))

/-- All preconditions computed here use the input, the request, or a projection from the
    original fitting qualifier. The target pathname and ELF observations are reread at publication. -/
def construct (src : ByteArray) (text : String) : Option {out : ByteArray // Publication src out text ∧
    printPath? out = .ok (some text.toUTF8) ∧ Realizes src out (setSearchPath false text.toUTF8) ∧
    StoredPaths src out (setSearchPath false text.toUTF8) ∧ FitPath.KeptObjects src out } := do
  let ⟨(),head⟩ ← (witness (Header.check src)).toOption
  let ⟨some ns,names⟩ ← (witness (pathNames? src true)).toOption | none
  let some old := ns.lookup 29 | none
  let ⟨prior,single,legacy,diff,literal⟩ ← verified (ns.lookup 29 = some old ∧
    (ns.filterMap fun x => if x.1 == 29 then some x.2 else none) = [old] ∧
    (ns.filterMap fun x => if x.1 == 15 then some x.2 else none) = [] ∧ old ≠ text.toUTF8 ∧ text.startsWith "@" = false)
  let s ← FitPath.select src (setSearchPath false text.toUTF8)
  let ⟨ws,changed,fresh,original,stored,objects⟩ ← FitPath.fitting src text.toUTF8 ns
  match one : s.rs.filter (fun r => Role.isPath (Operand.role (Reference.toOperand r))) with
  | [r] =>
    let i := Operand.index (Reference.toOperand r)
    let ⟨kind,clean,tags,slot,width,writes⟩ ← verified (Operand.role (Reference.toOperand r) = .dynamic 29 ∧
      0 ∉ text.toUTF8.data ∧ s.tags = [] ∧
      (StringPool.lookup (emit (Image.pool s.v) s.clean) i).toOption = some text.toUTF8 ∧
      i < 256^Operand.width (Reference.toOperand r) ∧ ws = s.writes)
    have renamed := (edit_reads (original none)).1
    let direct := fixed s r one kind clean tags (okOfSome slot) width
      (writes ▸ renamed) (writes ▸ stored) (writes ▸ objects) none
    have completed : assignPath src text.toUTF8 false none = .ok (emit src ws) := writes.symm ▸ direct
    return ⟨_,file text ns head names prior single legacy diff literal s.uncached completed changed fresh.2.2,
      fresh.2.2,renamed,stored,objects⟩
  | _ => none

end PathSource
#print axioms PathSource.construct
