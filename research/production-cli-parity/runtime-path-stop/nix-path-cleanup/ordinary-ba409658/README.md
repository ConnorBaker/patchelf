# Nix reference cleanup on the combined ordinary caller

On revision `ba409658e258ab1f15f7b4905f749b9c9407d891`, all 24 ordinary path setters produced the requested loader-visible path and retained the callable export. Half the resulting files kept the old store reference. A separate callable function that read the old spelling directly returned changed bytes after all four edits. These are three distinct observations of the same files. [Per-file results](results.json.gz) · [Source, scanner and executable digests](provenance.json.gz)

Six stripped AArch64 shared libraries started with the same RUNPATH ending in a real Nix store hash and package name followed by `/path`. For each, the public CLI set either the existing short SONAME spelling `$ORIGIN/new` or a fresh 156-byte spelling. Forcing RPATH yielded tag 15 in glibc's actual link map. The default yielded tag 29. A fresh process called the original public symbol by its original name and obtained 42 in every case. The scanner ran Nix's reference query on a serialization of the resulting file against the one original candidate. This measures reference membership for these files. [Fixture generator](../replay.py) · [Link-map observer](../../public-symbol-choice/mapped-paths/path.c) · [Lookup and call](../../compound-rename/callable/lookup.py) · [Nix scanner](../scanner/scan.cc)

| Original observation | Old reference after all four setters | Complete hash in resulting linked string pool |
| --- | --- | --- |
| Export name disjoint from old path | Absent | 0 |
| Export name shares final path component | Absent | 0 |
| Export name includes final 31 hash characters | Absent | 0 |
| Export name includes all 32 hash characters | Present | 1 |
| Export name is the whole original path | Present | 1 |
| Disjoint export and independent copy in read-only data | Present | 0 |

The independent-copy fixture started with two complete occurrences and retained the occurrence in read-only data. A glibc path observation or successful symbol call alone cannot establish whether a Nix closure reference survives. [24 reopening and scan results](results.json.gz) · [Nix reference implementation](https://github.com/NixOS/nix/blob/57b162a11bcf13902ab58d3303a0bfe0ac192b06/src/libstore/path-references.cc)

## Executed reads distinguish the placements

A second pair of stripped DSOs exports `read_hash(i)`. Real AArch64 instructions read each of the 32 original hash bytes from an address fixed by the linker. In the first DSO this address is inside the old path spelling. After short edits the function returned a zero followed by 31 ASCII X bytes. After growing edits it returned 32 zeros. In the control DSO the address lies in read-only data and all four results retained every original byte. In both DSOs glibc read the requested path in each mode. [Assembly](../code-read/read-hash.s) · [Native byte observer](../code-read/reader.py) · [All source and result reads](results.json.gz)

Two constructive interventions locate the conflict more precisely. Selecting the existing SONAME spelling via the original path index changed one file byte for RUNPATH and two for RPATH. Both native path and all 32 executed reads then held, and Nix found the old reference. Restoring the 32 bytes at their original address in the ordinary writer's growing outputs also satisfied both native observations. The same restoration in its short outputs overwrote the new terminator and glibc reported a longer path. These controls distinguish placement choice from the requested ELF meaning. An API that promises preservation of this specific original read must either preserve it or decline the edit. [Construction and checks](replay.py) · [Six counterfactual files and observations](results.json.gz)

## Replay

Use an AArch64 GNU/Linux environment with glibc, GNU as and ld, and Python. The recorded fixture sources were checked against `8204d06a87277dcd02ae3630fb41fd708720b4dc`. Rebuild the Nix scanner using the parent scanner packet, then regenerate the six sources using the parent generator with its historical three binaries. The complete 28-file historical result and five scanner controls were reproduced before this comparison. The scanner executable and its two linked Nix libraries have recorded digests. The packet binds the libraries used locally; it does not establish their reproducible build from source. [Scanner build](../scanner/README.md) · [Historical generation](../README.md) · [Digests and compiler arguments](provenance.json.gz)

From this directory, with absolute paths in the environment variables and fresh output directories, run

```sh
packet=$(cd .. && pwd)
python3 "$packet/replay.py" "$cpp" "$historical_baseline" "$historical_candidate" "$scanner" "$store_path" "$sources"
cc -Wall -Wextra -Werror "$packet/../public-symbol-choice/mapped-paths/path.c" -ldl -o "$path_reader"
python3 replay.py --editor "$combined_binary" --scanner "$scanner" --packet "$packet" \
  --sources "$sources" --path-reader "$path_reader" --store-path "$store_path" --out "$output"
gzip -dc results.json.gz | cmp - "$output/results.json"
```
