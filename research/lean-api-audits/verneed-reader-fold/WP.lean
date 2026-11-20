import Public
import Std.Do.WP
open Std.Do Patchelf.CLI.PathOccurrences
example (src s raw force out) :
    WP.wp (checkFast src s raw force out) = WP.wp (check src s raw force out) := by
  rw [checkFast_eq]
