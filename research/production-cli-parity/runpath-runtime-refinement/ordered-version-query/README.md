# Ordered versioned symbol lookup after a dependency rename

On production revision `72a39286`, if the source selects Linux i386 and `NeededReplacement.foreignReplace` succeeds, the exact returned file gives the same **first matching symbol row or absence** under the query defined here. The theorem quantifies over the lookup name and any shared eligibility test on an ordinal, its complete 16-byte symbol row and its interpreted version binding. It reopens the source with the requested provider renames and the output with no renames. Stored replacement, fitting-string placement and successful repair all reach the same comparison. Source qualification for acquiring the hash and version role is separate from this successful-writer law. [Public theorem](PublicWinners.lean) · [Both writer branches](ForeignCheck.lean) · [What the actual production check establishes](CheckedWinners.lean)

The executable query uses the production SysV and GNU name hashes. SysV elects a bucket and follows the decoded successor for each symbol in order. GNU uses the i386 bloom, bucket and complete acquired chain, filters each word by the name hash, and stops on the low terminal bit. The query checks each resulting ordinal's actual name before applying eligibility. It returns the first occurrence with its row and binding. An absent version table and an unsuccessful query in a present table have different results. [Query](OrderedQuery.lean) · [Executable example](QueryMain.lean)

## Distinguishing observations

| Source and edit | Projected winner at version index 14 | Measured guest result |
|---|---|---|
| Ordered SysV source, earlier editor | Ordinal 14, value 4096 changes to ordinal 31, value 4102. The corrected checker refuses this output. | `answer@V1` changes from 35 to 88. |
| Same source, corrected writer | Ordinal 14, value 4096 throughout both program roles. | 35 before and after. |
| Both eligible definitions share value 4096, earlier editor | The ordinal changes from 14 to 31. | The return value stays 35. |
| GNU source, earlier editor | The name `agmuAVEC` at index 14 changes from ordinal 40 to absent. | 35 changes to a missing lookup. |
| GNU source, corrected writer | Ordinal 40, value 4096 throughout both roles. | 35 before and after. |

The earlier and corrected writers took the same dependency rename. The replay exercises their actual files, including misses at version index 31. Version-free source and output give two absent-table observations. The ordered lookup route can still change in that case and the production check can detect it. At this revision those successful unversioned role reads contain no symbol rows or names, which prevents computing a general unversioned winning definition. [18 ordered queries and source/output hashes](controls.json) · [Native controls from revision eb7dd99a](../gnu-export-version-demand/lookup-routes/README.md) · [Unversioned source equation in the role proof](changes/Role.patch)

**An index does not identify a requested version name on its own.** In the original ordered SysV source, `answer@V1` returns 35 and `answer@V2` is missing. Flipping one byte at file offset `0x1ec` changes V1's `vd_hash` from `0x591` to `0x590`. The production checker accepts the two files with the empty rename list. Both projected index-14 queries still choose ordinal 14, value 4096. In the modified file the actual `dlvsym("answer","V1")` is missing. This is a controlled mutation, separate from the candidate writer's outputs. A named-version theorem needs the provider's actual VERDEF hash and first Verdaux name at the elected index. Provider scope, interposition, IFUNC execution, runtime load addresses and code bytes also lie beyond the row-level theorem. The `definedAt` example restricts the candidate to a defined, nonzero, GLOBAL function and a supplied version index. [One-byte control and both fresh guest lookups](controls.json) · [Native glibc version-match reference](../gnu-export-version-demand/README.md)

## Source coverage

The source-role qualifier reads each program-header role's own DYNAMIC, version and symbol data. For positive GNU acquisition the source supplies the actual mapped header, bloom and heads, the low-bit walk from the largest head to its terminal, and the whole mapped chain span acquired by this reader. Every reached ordinal lies between the lowest active head and the returned count. The additional full-span read can include unused gaps. The SysV proof uses finite distinct source paths and actual decoded edges. Overlapping suffixes are valid. It identifies the first stored edge for every reached ordinal and derives a sufficient walk bound from the distinct recorded keys. The qualifications impose no proposed output or hypothetical writer-success test. [Incremental GNU law](changes/GNUReach.patch) · [Incremental SysV law](changes/SysVReach.patch) · [Version fields and role election](RouteFields.lean)

The order refinement for SysV shows that for **each name** the observed ordinal list is the complete source path from its hash-selected head. For GNU it compares the complete ordered per-name list with running the same decision procedure against individual mapped source words. The latter requires agreement between the production reader's contiguous and byte-by-byte mapping paths. A successful whole-span read derives each in-range subread, even across layered mappings and zero-filled bytes. This supporting result reuses the existing page-origin theorem. [SysV source order](SysVOrder.lean) · [GNU source order](GNUOrder.lean) · [Mapped word proof](MappedWord.lean) · [Shared page-origin source](../../foreign-stored-needed/page-authority/PageOrigin.lean)

## Cost and verification

The complete actual `foreignReplace` production cone has 46 local modules and 18,398 physical lines. Adding the public ordered-winner theorem gives 50 modules and 18,599 lines, a 201-line research increment. Its executable witness uses 14 modules and 3,650 lines. Across the separate source acquisition, mapped-read refinement, runtime query, public proof and executable controls, the union is 61 local modules and 19,936 physical lines. The 15 research modules contribute 1,538 lines. Five adapted predecessor modules grew from 681 to 761 lines. They are stored as patches against the previous receipt. Another 86 lines are an existing shared page-origin source. The enlarged proof family costs more than the previous 808-line count-only package. Production files changed by this research commit total zero. [All source counts and compiler import edges](audit.json) · [Predecessor](../version-hash-reach/README.md)

The selected parent is the exact production git tree `72a39286`. Its 46-module closure reused 42 modules from the independently recorded `c7e8e234` production build after checking source, ancestor and artifact identities. Four affected production modules and every selected research module were rebuilt. Across the combined graph 619 project transitive bindings were recorded and 507 research-owned declarations passed the standard-axiom audit under Lean 4.29.1. The original development artifact changed while an owner was compiling the role theorem. All published checks use the isolated pinned tree. [Production ancestor records](production.json) · [Source pins](sources.json) · [Audit](audit.json)

## Replay

Supply the 4.29.1 SDK and production `72a39286` checkout. The optional `--parent` points to the previously verified `c7e8e234` production Lean directory. Without it, the verifier builds the 46 production sources in a fresh directory. For the native controls, generate the sibling lookup-routes files on the recorded i386 toolchain. Pass the directory containing the guest driver and its two dependencies with `--guest`. The runner verifies the changed source hash and the actual guest outputs.

```sh
python3 verify.py --sdk "$SDK" --project "$PRODUCTION/lean" --out "$FRESH"
python3 audit.py --sdk "$SDK" --imports "$FRESH/imports" --sources "$FRESH/source" \
  --project "$PRODUCTION/lean" --out "$AUDIT"
python3 controls.py --sdk "$SDK" --imports "$FRESH/imports" --sources "$FRESH/source" \
  --routes "$ROUTE_FIXTURES" --guest "$GUEST_INPUTS" --sysroot "$I386_SYSROOT" \
  --qemu "$QEMU_I386" --out "$NEW_CONTROLS"
```
