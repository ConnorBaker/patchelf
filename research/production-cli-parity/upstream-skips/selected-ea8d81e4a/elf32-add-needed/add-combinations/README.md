# Ordinary ADD combinations: request set versus source duplicates

This independent check executes existing editors, not a new native build.
The four original GNU/LLD ordinary/2MiB `simple.c` controls are the immutable
archive in the parent directory (`3cdde85c`). Each has original NEEDED
`[libc.so.6]`. The exact four input hashes are in the parent manifest. No new
binary fixture is retained.

The candidate is actual normal `Main` at integration
`50847dbf7e3fc55f6bb1842c99b9680b94f5a63d` (layout source `e1251dd827f14ca40657c040d5493183322422ec`), executed through Lean 4.29.1. Before releasing the
borrow, all 145 transitive source hashes, all facets and 341 recorded direct
project bindings were independently checked against `normal42.gz`. This is
not a native candidate execution or new kernel/source-usefulness proof.
The native comparator selected as 0e78 is the authenticated 42bf executable
SHA256 `26c28a9e1a51f67d73a6482b27a9abeb97f2213ec98e6c8b9d7e3dd3a957052e`.
Upstream is pinned 2b4b49d3 binary SHA256
`48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261`.

## Exact command meaning

The request is `--add-needed NAME` repeated within one invocation. Upstream
`addNeeded(const std::set<std::string>&)` (`src/patchelf.cc:1917`) appends
strings in sorted request order, shifts the original active rows as a group,
and writes that new prefix. It does not remove an already-present old row.
The existing Lean `ClassView.nameSet` sorts distinct counted byte names;
`addedDynamicStrings names refs` already denotes precisely the same prepend.
There is no need for a second desired-meaning function.

For a source dependency sequence `old`, the observation is
`sortedDistinct(requestNames) ++ old`. In particular:

| Request on original | Expected nominal and mapped NEEDED |
| --- | --- |
| foo | foo, libc |
| foo, foo in one invocation | foo, libc |
| foo, bar in either argv order | bar, foo, libc |
| already-present libc | libc, libc |
| foo, libc in either argv order | libc, foo, libc |
| foo reissued on a successful first-ADD file | foo, foo, libc |

Abbreviations in this table mean `libfoo.so`, `libbar.so`, `libc.so.6`.
Same-invocation duplicate requests are byte-identical to one request in C++
on all four originals, and in Lean on both GNU originals. Reversed two-name
requests produce byte-identical successful files. Reissue is intentionally a
different operation from normalizing duplicate argv; deduplicating against the
source would silently change upstream behavior.

## Results and limits

There are eight cases per original: seven fresh-source request patterns and
one reissue. Upstream succeeds 32/32, selected native 16/32, and the candidate
20/32. Every publication independently reopens the nominal SHT_DYNAMIC/link
pool and mapped PT_DYNAMIC/runtime pool; both have exactly the expected order.
Every input remains unchanged. All refusals keep the destination sentinel;
the selected-native controls also check its 0640 mode.

Both GNU originals pass all eight cases in all three editors. Selected native
refuses every LLD case. The candidate admits the single foo and already-present
libc requests but refuses duplicate raw foo argv, either order of two names,
either order of foo/libc, and reissue (six cases per LLD original).
The raw duplicate fails with `missing spare dynamic row`; reissue fails with
`insertion splits existing backing`. The rescue dispatch matches raw `[name]`
after the original writer fails, even though the original writer normalized
its requests first. Thus two equal desired requests currently have different
supported command domains. This is not a wrong-byte publication.

The selected native cannot produce its own first LLD ADD output. Its two LLD
reissue commands therefore use the candidate's independently valid successful
first-ADD output; `selected.json.gz` explicitly marks that source distinction
and its hash. These are not claimed selected-native roundtrips. The other
30 selected-native commands use the original or their own successful GNU
first output. The portable runner instead labels an unavailable own-editor
reissue as not run.

These originals have no `.note.nixos.ldcache`; the candidate fallback explicitly
checks named-cache absence. This comparison exercises request normalization,
capacity and layout applicability, not cache invalidation or reconstruction.
Its reader models ordered 4KiB file-page contributions, even on the large
max-page-size inputs. Prior parent guest tests remain separate; this matrix
adds no new lazy/eager loader claim, section-independent alias guarantee or
all-page-size theorem. Official suite counts are unchanged.

## Smallest integrating consequence

Normalize before the singleton rescue dispatch using the existing `nameSet`.
That admits the identical-argv LLD request without changing its meaning or
introducing another allocator. The writer owner has this isolated followup.
For more than one normalized name, one ordered prepend can replace the serial
semantic construction: append the spelling payload once, construct the whole
new row prefix, and reserve `count * dynamicStride` using original resources.
It must preserve original rows and mapped DEBUG write permissions and derive
the source-to-output readback once. This can avoid repeated source acquisition
and intermediate composition. It is a justified realization direction, not
an implemented replacement or measured source saving in this packet.
Reissue remains a separate source-geometry problem; normalizing argv alone
cannot repair `insertion splits existing backing` on the already edited file.

## Replay

`python3 replay.py --repo REPO --editor cpp=REFERENCE --output RESULTS`
repeats all 32 upstream cases using only the parent Git archive and Python.
This exact portable invocation was rerun successfully (`portable-cpp.json.gz`).
Add `--editor selected=PATCHELF` for a recovered native editor. Optional
`--prefix VERIFIED_508_PREFIX --lean SDK/bin/lean` verifies all recorded source
and facet hashes and issues the normal Main calls from a generated IO driver.
This requires an existing matched prefix, not a compiler upgrade or native
link. The comparison receipts include exact output/input hashes, ordered
observations, DT_DEBUG coordinates/backing and refusal records. The lower
ledger records the tier used; it is not a bundled SDK or compiled cache.
