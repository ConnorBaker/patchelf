import Pipeline
namespace OriginalPlacement
open Patchelf Elf ClassView MappedPathSet

/-- After the old move refuses, the ordinary handler realizes the first compatible
    original placement and performs precisely its remaining full checks. -/
theorem ordinaryFromOriginal {input raw : ByteArray} {e : ElfFile} {s : PathNameSource}
    {base load} {p : Pool} {first last k : Nat} {reads : Reads} {why : String}
    (prior : CLI.moveOrdinaryPool input e raw = .error why)
    (seen : pathNameSource input = .ok (some s))
    (eligible : withOriginalRole input e pure = .ok s)
    (linked : s.linked[0]? = some base) (unique : loads input s = #[load])
    (pool : withPool input s raw pure = .ok p)
    (resources : acquire input s p.cut p.endVA p.alignment p.payload = .ok (first,last,reads))
    (room : k < (last-first)/p.alignment+1) (later : first+k*p.alignment ≠ first)
    (earlier : ∀ j < k, ¬Compatible reads p.payload (first+j*p.alignment))
    (accept : Compatible reads p.payload (first+k*p.alignment)) :
    (CLI.moveOrdinaryPool input e raw <|> CLI.moveOrdinaryPool input e raw true) =
      (realize input s raw true p (first+k*p.alignment) >>= cleanAndValidate input e raw s) := by
  have chosen := leastFromOriginal resources room later earlier accept
  have writer : moveRawPool input s raw true true = realize input s raw true p (first+k*p.alignment) := by
    rw [writerFactors,poolBind linked unique,pool]
    change (versionPoolAddress input s p.cut p.endVA p.alignment p.payload >>= _) = _
    rw [chosen]; rfl
  rw [prior]
  change CLI.moveOrdinaryPool input e raw true = _
  rw [ordinaryFactors,roleBind seen,eligible]
  change (moveRawPool input s raw true true >>= _) = _
  rw [writer]

#print axioms ordinaryFromOriginal
end OriginalPlacement
