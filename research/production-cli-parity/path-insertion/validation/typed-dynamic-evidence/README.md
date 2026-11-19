Theorem `TypedDynamic.original_decode` derives the actual production
`Decode.decodeDynamic` result after `SourceStage.originalStage` and the actual
interior `ProductionInsertion.copyPool`. Its conditions describe original source
rows, source-selected slots, source numeric fit/separation and original write
resources. It assumes no target decoder or validator success.

`TypedDynamic.insert` rewrites the elected STRTAB/STRSZ values, appends the requested
path and retains the *next source slot* as the final NULL. The overwritten first
NULL's residual need not equal that next slot's residual. Actual-reader controls
use residuals 11 and 22 to distinguish these policies. They are finite evaluations;
the separate universal decoder theorem covers arbitrary next-slot residuals.

The intrinsic typed laws establish last/unique NULL and string-reference bounds
from original string-reference bounds, pool growth and the new path index bound.
The integration owner supplies actual source parser grounding, discharges these
bounds, and composes `ElfFile.IsValid`. This package does not independently prove
the full public operation or source applicability for all ELF files.

Sources are committed in `6e55aa7`; `receipt.json` records exact hashes and costs.
The three modules add 375 physical / 352 nonblank lines. Imported source-stage
and NativeWord proofs remain dependencies, with no retirement claim. The owned
module audit includes compiler-generated auxiliaries/equations (67 declarations);
only propext, Classical.choice and Quot.sound occur.

Reproduction requires the pinned production Lean 4.29.1 and a consistent parent
import cut containing source-stage commit `9a7977b` (DynamicRows, SourceStage,
OriginalFields, Owners), production library dependencies, and NativeWord source
hash beginning `2f8f178e` from the typed-table owner. No object files are published.
Run with a fresh output directory:

```
python3 replay.py --lean /path/to/lean-4.29.1/bin/lean \
  --imports /consistent/parent/imports:/nativeword/imports:/production/imports \
  --out /fresh/output
```

Owner direct compilation/audit is distinguished from the integration reviewer's
full coherent production build. Failed exploratory sources remain in the private
stage; published logs describe only these exact successful sources.
