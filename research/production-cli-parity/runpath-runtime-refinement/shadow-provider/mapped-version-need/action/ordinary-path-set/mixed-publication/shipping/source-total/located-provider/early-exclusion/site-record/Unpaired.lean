import Patchelf.Elf.MixedPathSpelling
open Patchelf.Elf ClassView StoredNeeded NeededReplacement
example (site : PathIndex) (a b : Span) :
    (((#[site,site].zip #[ByteArray.empty]).zip #[a,b]).size = 1) := by simp
example (site : PathIndex) (a : Span) :
    (((#[site].zip #[ByteArray.empty]).zip (#[] : Array Span)).all
      (fun ((p,g),w) => p.counted.isSome || maySpell {} {} g w a a)) = true := by simp
