import Std.Do.WP.Monad
open Std.Do

example (onSuccess : Unit → Prop) :
    wp⟦Except.error "invalid original path" : Except String Unit⟧
        post⟨fun x => ⌜onSuccess x⌝, fun _ => ⌜False⌝⟩ =
    wp⟦Except.error "cache invalidation required" : Except String Unit⟧
        post⟨fun x => ⌜onSuccess x⌝, fun _ => ⌜False⌝⟩ := rfl

example : (Except.error "invalid original path" : Except String Unit) ≠
    Except.error "cache invalidation required" := by
  intro h
  have e : "invalid original path" = "cache invalidation required" := Except.error.inj h
  exact (by decide : "invalid original path" ≠ "cache invalidation required") e
