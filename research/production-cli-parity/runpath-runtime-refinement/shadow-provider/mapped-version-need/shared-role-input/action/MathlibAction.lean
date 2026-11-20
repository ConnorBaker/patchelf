import Action
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.End

open Patchelf.Elf.MappedRequirements

instance : MulAction (Function.End ByteArray) Observation where
  smul f s := s.rename f
  one_smul := observation_id
  mul_smul f g s := (observation_comp s g f).symm

example (s : Observation) (f g : Function.End ByteArray) : (g * f) • s = g • f • s := mul_smul ..
