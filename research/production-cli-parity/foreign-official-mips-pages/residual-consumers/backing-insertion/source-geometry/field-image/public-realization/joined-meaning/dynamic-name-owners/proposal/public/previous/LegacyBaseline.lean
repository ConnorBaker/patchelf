import PublicFile
open Patchelf Elf ClassView
namespace Patchelf.Research.Growth.Legacy
abbrev preflight := Growth.preflight
theorem samePlan (h : preflight v src=.ok plan) : Growth.preflight v src=.ok plan := h
def scrub (v : View) (src : ByteArray) := preflight v src >>= fun (a,rs) => erase src a rs
theorem scrubSame (h : scrub v src=.ok b) : mipsPathSource v src false=.ok b := by
  rw [scrub_requires]
  exact h
end Patchelf.Research.Growth.Legacy
