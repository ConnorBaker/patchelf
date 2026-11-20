import Borrow
import ReadPath
open Patchelf.Elf Patchelf.CLI
namespace FirstStage

/-- Qualify growth solely with reads selected from the original input. -/
def FreeGrowth (src : ByteArray) (e : ElfFile) : Prop :=
  ∀ i old, e.dynamicIdx = some i → e.sections[i]? = some old →
    (e.phdrs.zipIdx.toList.flatMap fun x =>
      if x.1.type == Layout.PhType.PT_DYNAMIC && x.1.offset == old.offset && x.1.vaddr == old.addr
      then dynamicSizeReaders src e i x.2 else []) = []

theorem freeGrowth_retains {src before} (free : FreeGrowth src before) (out : ByteArray) (edited : ElfFile) :
    retainsDynamicSizeBytes src out before edited = true := by
  cases sel : before.dynamicIdx with
  | none => simp [retainsDynamicSizeBytes,sel]
  | some i =>
    cases orig : before.sections[i]? with
    | none => simp [retainsDynamicSizeBytes,sel,orig]
    | some old =>
      cases target : edited.sections[i]? with
      | none => simp [retainsDynamicSizeBytes,sel,orig,target]
      | some new => exact ExtentReads.unborrowed before edited src out sel orig target (free i old sel orig)

/-- The original decoded source and absence of borrowed size-field reads imply
    the normal typed CLI stage computes these exact bytes. -/
theorem stage (opts : Options) (src : ByteArray) (e : ElfFile) (path : ByteArray)
    (defs : Option (ClassView.SourceDefinitions src)) {v : ValidElfFile}
    (decoded : Adapter.ofElfFile e = .ok v) (present : v.dynamic.isSome)
    (free : FreeGrowth src e) :
    runDynOp (source := some src) opts "setRpath" e
      (fun tv h => replacePathBytes src e tv opts.forceRpath path h defs) =
      .ok (.bytes (encodeEditWith opts.pageSize e (Adapter.toElfFile e
      (replacePathBytes src e v opts.forceRpath path present defs)) (some src))) := by
  unfold runDynOp
  simp only [decoded]
  split
  · rename_i eq; simp [eq] at present
  · simp [freeGrowth_retains free]
end FirstStage
#print axioms FirstStage.stage
