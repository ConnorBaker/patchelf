# Selecting a unique DYNAMIC value

Production commit `5df9b2da` changes the body of `ClassView.dynamicValue` on `2e1ce7d0`. It filters the actual row array by tag and returns the value of a singleton match. The former implementation zipped every row with its ordinal, filtered the ordinals and indexed the original array. `uniqueIndex` remains available to consumers that need an ordinal, including the version-symbol writer.

With no match or multiple matches, including repeated identical values, both definitions return `Except.error s!"expected one {role}"`. With one match they return its numeric value, including zero. The `missing` argument remains usable by name for source compatibility. The lookup that formerly could produce this diagnostic always used an in-bounds index. The old/new comparison proves equality of complete `Except` values for arbitrary rows, tag and both diagnostic strings. Its projection proof compiles against the genuine old and new declarations separately. The independent finite diagnostic and index/filter workload receipt is commit `0a9a4e04`.

The two production callers take different input containers. The array reader operates on an array. The stored RUNPATH reader operates on its existing list. The proof in `receiver/StoredCoordinate.lean` equates their full results after translating the list reader's one fixed error. It then applies the existing theorem `StoredRunpath.uniqueValue_filter_paths` to the actual array selector, including its failure cases. This 22-line optional proof has no execution cost. Its singleton comparison adapts the independently proved list observation in `0a9a4e04`. The selected research proof in `comparison/FitSelectors.lean` uses the stock array filter directly. `production.patch` records the one-file product change, five inserted and four removed lines. The full ordinary production Main source closure increases from 29,371 to 29,372 physical lines in the 105 product modules counted by the pure source reverse.

## Work and evidence

For n rows and k matching occurrences, the selected filter examines all n rows and retains k matches. It avoids the former n indexed pairs as well as the second indexed lookup. The bounded alternate in `early-scan/EarlyScan.lean` keeps one candidate value and stops on the second match. A missing tag or a single hit still requires inspection through the final row. This alternative stayed experimental because the direct filter exposes the stock array projection used in the actual proof, and measured ordinary single-hit timings varied across repeats. Inputs with many duplicates can favor early termination materially.

The replay uses 4,000 rows and 100 queries per case. Ninety-five query the selected tag and five query a missing tag. In the initial-two and all-match layouts the alternate registered approximately 157,400 interpreter heartbeats against approximately 2,436,800 for the selected filter. In the missing, single and end-duplicate layouts both used approximately 2,436,000–2,437,000. All corresponding checksums agreed. Each TSV line records algorithm, layout, checksum, heartbeat difference and elapsed nanoseconds. The logs preserve two timed passes. Absolute wall times were affected by other work on this machine. These are Lean-interpreter runs. This packet makes no claim about native latency, resident memory, or a rebuilt native executable.

## Replay

From a repository with the pinned Git objects, pass the old and new source-consistent Lean library directories, the Lean 4.29.1 SDK root and a fresh output directory. The comparator materializes the exact definitions from Git (`2e1ce7d0`, `5df9b2da`, and historical research `198b29cb`). The script compiles the two diagrams, the consumer projections, the list bridge and the bounded resource trial. It kernel-replays the proof modules and checks every timing pair's checksum.

```sh
./verify "$old_lib" "$new_lib" "$sdk" "$fresh_output"
```

`binding.json` gives the changed source, compiler facets, direct parents and hash of the full product binding receipt. The compared source definitions, stock filter lemmas and Git-backed projection harness were provided by the comparison owner. Proof-only code and benchmark drivers are outside the product source count.
