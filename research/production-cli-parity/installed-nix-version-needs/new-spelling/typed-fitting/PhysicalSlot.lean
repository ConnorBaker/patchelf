import OriginalInputs
import Bridge
open Patchelf.Elf Patchelf.Elf.Encoder Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI Patchelf.Research.PoolFactor
namespace Patchelf.Research.FittingSlot

def Accepted.span (a : Accepted src text e mode) : Span :=
  ⟨(e.sections[a.pool]'a.before.pool.inside).offset.val+a.start,a.stop-a.start+1⟩

def Accepted.words (a : Accepted src text e mode) : Words :=
  [(a.span,rewritePathRange (a.span.bytes src) 0 (a.stop-a.start) text)]

structure Wire (a : Accepted src text e mode) : Prop where
  content : (e.sections[a.pool]'a.before.pool.inside).content = .strtab a.typed.dynstr.toTable
  normalized : encodeBody e = src
  sourcePool : a.typed.dynstr.bytes =
    (Span.mk (e.sections[a.pool]'a.before.pool.inside).offset.val a.typed.dynstr.size).bytes src
  backed : (e.sections[a.pool]'a.before.pool.inside).offset.val+a.typed.dynstr.size ≤ src.size
  separated : ∀ s ∈ e.sections.toList.drop (a.pool+1), Separated (encodedFileSize e) a.span.pos a.span.len s

instance (total pos len : Nat) (s : Patchelf.Elf.Section) : Decidable (Separated total pos len s) := by
  unfold Separated
  infer_instance

def physical (a : Accepted src text e mode) : Option (PLift (Wire a)) := do
  let old := e.sections[a.pool]'a.before.pool.inside
  let pool := a.typed.dynstr
  let ⟨content⟩ ← fact (old.content = .strtab pool.toTable)
  let ⟨base⟩ ← fact (encodeBody e = src)
  let ⟨window⟩ ← fact (pool.bytes = (Span.mk old.offset.val pool.size).bytes src)
  let ⟨cap⟩ ← fact (old.offset.val+pool.size ≤ src.size)
  let after := e.sections.toList.drop (a.pool+1)
  let ⟨sep⟩ ← fact (after.all (fun s => decide (Separated (encodedFileSize e) a.span.pos a.span.len s)) = true)
  return ⟨⟨content,base,window,cap,by
    intro s hs; exact of_decide_eq_true (List.all_eq_true.mp sep s hs)⟩⟩

theorem Wire.ordinary (a : Accepted src text e opts.forceRpath) (w : Wire a) :
    replacePathRowsBytes opts src e text = .ok (.bytes (emit src a.words)) := by
  have upper := a.before.replace (opts := opts)
  have hi : a.start + (a.stop-a.start) = a.stop := Nat.add_sub_of_le a.before.ordered
  have bytes := encode_pool_word src text e a.pool a.start (a.stop-a.start)
    a.typed.dynstr.toTable a.before.pool.inside w.content w.normalized w.sourcePool w.backed
    (by simpa only [hi] using a.before.bound) w.separated
  rw [upper]
  exact congrArg (fun b => Except.ok (ε:=CliError) (RunResult.bytes b)) (by
    simpa only [hi] using bytes)

end Patchelf.Research.FittingSlot
