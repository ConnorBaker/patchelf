import Build
import Editor.ResolutionCache
open Editor ResolutionSearch PackageSearch
namespace PackageSearch

def filesystem (src : ByteArray) (trace : Option (ByteArray → IO Unit)) : Request → IO Bool
  | .eligible f => SearchPath.provider src f trace
  | .deferred d => searchHint d
  | .readable f => readableFile f
  | .trace msg => do
    if let some sink := trace then sink msg
    return true

theorem shrink_source (src path : ByteArray) (libraries prefixes : List ByteArray)
    (trace : Option (ByteArray → IO Unit)) (model : Request → StateM σ Bool) (state : σ) (w t)
    (given : Replies (filesystem src trace) ((shrink path libraries prefixes trace.isSome).forecast model state).2.2 w t) :
    SearchPath.shrink (fun p => SearchPath.provider src p trace) path libraries prefixes trace w =
      .ok ((shrink path libraries prefixes trace.isSome).forecast model state).1 t := by
  have e := (shrink path libraries prefixes trace.isSome).replay model state given
  rw [Search.shrink_actual] at e
  cases trace with
  | none => exact e
  | some sink =>
    have unitPure : (fun _ : Unit => (pure () : IO Unit)) = pure := by funext x; cases x; rfl
    simpa only [Option.isSome_some,ite_true,filesystem,bind_assoc,pure_bind,unitPure,bind_pure] using e

theorem descriptor_source (src : ByteArray) (names : List (Nat × ByteArray))
    (trace : Option (ByteArray → IO Unit)) (model : Request → StateM σ Bool) (state : σ) (w t)
    (given : Replies (filesystem src trace) ((build names trace.isSome).forecast model state).2.2 w t) :
    descriptor names trace w = .ok ((build names trace.isSome).forecast model state).1 t := by
  have e := (build names trace.isSome).replay model state given
  rw [Search.build_actual] at e
  cases trace with
  | none => exact e
  | some sink =>
    have unitPure : (fun _ : Unit => (pure () : IO Unit)) = pure := by funext x; cases x; rfl
    simpa only [descriptor,Option.isSome_some,ite_true,filesystem,bind_assoc,pure_bind,unitPure,bind_pure] using e

/-- The modeled descriptor in both original note readers is enough for successful no-write BUILD,
    even when probes return different answers on successive calls. -/
theorem build_repeat (src desc : ByteArray) (ns : Dynamic.Names) (pg : Option Nat)
    (original : Dynamic.namedNames? src = .ok (some ns))
    (note : ResolutionNote.inspect src = .ok ⟨some (some desc),[desc]⟩)
    (model : Request → StateM σ Bool) (state : σ)
    (forecast : ((build ns false).forecast model state).1 = .ok desc)
    (given : Replies (filesystem src none) ((build ns false).forecast model state).2.2 w t) :
    ResolutionCache.build src pg none w = .ok src t := by
  have observed := descriptor_source src ns none model state w t given
  rw [show (none : Option (ByteArray → IO Unit)).isSome = false from rfl,forecast] at observed
  simp only [ResolutionCache.build,original,IO.ofExcept,pure_bind]
  change EST.bind (descriptor ns none) _ w = _
  simp [EST.bind,observed,ResolutionNote.publish_same pg note]
  rfl

end PackageSearch
