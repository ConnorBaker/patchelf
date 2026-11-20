# Measuring the unique DYNAMIC coordinate reader

On every input, the original reader's second, caller-supplied diagnostic can be removed without changing the result. An index selected by the singleton match came from the original indexed rows. Empty matches and multiple matches return the first diagnostic, including when the supplied role text is empty. A genuine selected value zero remains `.ok 0`. The former code can return a string equal to the second diagnostic when the caller spells both diagnostics identically.

The original source is 2e1ce7d0 and the direct array-filter candidate is 5df9b2da. Seven independent case values agree, including duplicate rows with identical and different values. Fourteen numeric-coordinate queries over the two physical DYNAMIC tables from the genuine split-store fixture agree. Both programs were interpreted under Lean 4.29.1. `actual.py` checks the source hash and extracts its two known little-endian DYNAMIC tables.

| 8,000 rows, 25 calls per process | Old small allocations | Candidate small allocations | Old ms | Candidate ms |
|---|---:|---:|---:|---:|
| Single occurrence | 1,408,540 | 1,208,414 | 147.6 | 73.7 |
| No occurrence | 1,408,554 | 1,208,436 | 82.3 | 61.4 |
| Two occurrences | 1,408,535 | 1,208,417 | 94.3 | 51.2 |
| Every row matches | 1,408,554 | 1,208,436 | 179.7 | 121.3 |

Medians cover three alternating runs. The table labels refer to tag 5. One of every 19 calls uses absent tag 10. `IO.getNumHeartbeats` counts small allocations on the current thread; the counter brackets the measured calls and checksum loop, after constructing the input. The corresponding monotonic times describe this interpreted workload. The candidate still filters the full array, even when the second matching row settles the result.

## Reuse at the actual list reader

`StockCoordinate.lean` proves equality to `StoredRunpath.uniqueValue rows.toList tag` with the role diagnostic mapped at the boundary. It imports the prior comparison proof and the actual list reader. The all-input list bridge and impossible distinct second error were checked using only propext and Quot.sound. This permits reuse of list laws such as `uniqueValue_append`. A product-level import from `ClassPlacement` to `StoredRunpathReader` would introduce a cycle through `StoredNeeded` and `ClassCacheNotes`. The list reader belongs to consumers that already acquire lists. Using this theorem does not require converting the array to a list at runtime.

The separate carrier experiment calls the actual stock list reader with either a precomputed list or a fresh array-to-list conversion at every call. Separate non-inlined entry points keep those operations distinguishable. For absent tags, the two paths consumed 16,317 and 216,317 small allocations across the same 25 calls on 8,000 rows. For a single hit these counts were 16,335 and 216,311, for two hits 16,346 and 216,298, and for all hits 208,317 and 216,317. A preliminary probe allowed the compiler to share the precomputed list with the conversion path and could not distinguish them. These interpreted measurements give a reason to benchmark the stock list implementation behind a lower shared API when comparing a future production candidate.

## Complete interpreted qualifier

The public ModeCases driver was warmed once for each graph, then run five times per graph in alternating order using the same two original split-store inputs. All 12 invocations returned identical stdout with four original-source qualifications each. The median end-to-end process time was 2.267 s before the change and 1.993 s after it. The five-run ranges were 1.797–2.707 s and 1.888–3.483 s respectively. Each process includes Lean startup, imports, source elaboration, original-file parsing, all four qualified reads and printing. The one-minute load exceeded the 20 logical processors throughout the measurement endpoints. These timings establish matching complete process outcomes under load; a speedup attributable to the selector remains unmeasured in isolation at this boundary.
