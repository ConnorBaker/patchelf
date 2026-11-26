import GrowthElf
import GrowthReadLaws
import Std.WP

namespace ElfDenotation.Growth.WPComparison
open Lean.Order Std.WP

/-- Interpret the SAME reader at a fixed actual buffer. Footprint replay is a
separate contract: this interpretation preserves precisely the returned result. -/
@[instance_reducible] def valueWP (file : Buffer) : WPMonad GrowRead Prop (String → Prop) where
  toWP _ := {
    trans reader := ⟨fun post errors => wp (reader.run file).value post errors⟩
    trans_monotone reader := by
      intro post post' errors errors' herr hpost
      exact WP.wp_monotone (x := (reader.run file).value) hpost herr
  }
  pure_le_wp_pure value post errors := by
    change post value → wp ((pure value : GrowRead _).run file).value post errors
    rw [GrowRead.value_pure_instance]
    exact id
  bind_le_wp_bind reader next post errors := by
    change wp (reader.run file).value
      (fun item => wp ((next item).run file).value post errors) errors →
      wp ((reader >>= next).run file).value post errors
    rw [GrowRead.value_bind]
    exact WPMonad.bind_le_wp_bind (m := Except String) _ _ _ _

theorem success_iff_wp (file : Buffer) (reader : GrowRead Unit) :
    (reader.run file).value = .ok () ↔
      (letI := valueWP file; wp reader (fun _ => True) (fun _ => False)) := by
  change (reader.run file).value = .ok () ↔
    wp (reader.run file).value (fun _ => True) (fun _ => False)
  cases result : (reader.run file).value with
  | error error => change (Except.error error = Except.ok ()) ↔ False; simp
  | ok value => cases value; change (Except.ok () = Except.ok ()) ↔ True; simp

#print axioms valueWP
#print axioms success_iff_wp
end ElfDenotation.Growth.WPComparison
