# Composing SONAME and search-path edits on an AArch64 package

The frozen 24cb1f87 candidate publishes both growing names on case 77. The same bytes run as a Linux main program with exit status 53 and expose the byte `sampled = 0` when opened as a glibc DSO, as they did before editing. With RPATH the published file starts with SHA-256 `d55115a8`; with RUNPATH it starts with `9576443e`. Reversing the option order or adding `--debug` gives identical files in each mode. [All original and final observations](results.json.gz)

| 29 requests per implementation | Returned success | Published main byte changed from 53 to 0 | Refusals |
|---|---:|---:|---:|
| Selected 3e473afc native | 12 | 6 | 17 |
| Provisional standalone-selector VM | 13 | 2 | 16 |
| Final 24cb1f87 VM | 25 | 0 | 4 |
| Upstream 2b4b49d3 native | 29 | 0 | 0 |

The two requests that distinguish the provisional selector are `--set-soname libwith-a-long-new-provider-name.so --print-needed` on the unmarked and cache-marked sources. Neither has a NEEDED row, so the requested print emits nothing. The provisional `soleSoname?` guard admits plain SONAME and `--debug`, but excludes `--print-needed`. Its separate placement and final check both disappear, and the original unsafe output is published. The selected 3e473afc native also loses the main byte on plain and debug SONAME. [Provisional selector probe](Selector.lean) · [Original single-edit causal result](../README.md)

In 24cb1f87, `ordinaryPathBody` elects the full input on the supported AArch64 ET_DYN string-edit path. `flagRunActions` applies `setWholeSoname` to the current bytes and then reads the path from the changed state. `checkSoname` computes the new last SONAME and retains the registered earlier names. The terminal checker rechecks SONAME and activated objects on the final bytes. On these examples a print no longer loses the check. Requesting the unchanged SONAME alongside a changed path now yields exactly the same bytes as the bare path request in both modes. Repeating both original texts with FORCE returns the original bytes; without FORCE it changes RPATH to RUNPATH and retains both object observations.

On the marked fixture, standalone SONAME preserves the exact named cache payload `b0ce077ac86af0965a7acf55134671e7f25a76155ef073ac3f5948a214b8df97`. Adding a changed path removes the named cache, including when the old SONAME text is requested. A cached loader's later decisions were outside the probe.

Four feasible requests still refuse with `requested path or retained symbol/string meaning changed`. The case-77 variant with an earlier SONAME `sampled` admits unchanged-name/unchanged-path FORCE and mode-only retagging but refuses growth of both names. On the second DSO its first SONAME shares a pool index with NEEDED `libzzroledep.so`. The three refused variants change the last SONAME to `freshalias` and set a longer path in two operand orders or FORCE mode. Upstream publishes the requested final name and path while preserving the earlier SONAME and dependency. The library still calls its provider and returns 42. In the same process `RTLD_NOLOAD` resolves `freshalias` to the edited object and `libzzroledep.so` to a different handle. These refusals preserve the destination. Every request that succeeded on selected 3e473afc still succeeds on 24cb1f87 in this matrix. [Last-occurrence and actual provider experiment](../last-role/README.md)

## The earlier SONAME distinguishes the writer from the complete command

On the same duplicate-name source, change only the first SONAME’s string offset from 8 (`sampled`) to 1 (`_start`) or 16 (`libsample.so`). Every original has the same effective SONAME. Set it to `fresh-role.so` and the path to `/root/longer/relocated/path`. On the bytes reached after SONAME, the typed reconstruction assigns its new effective name to both SONAMEs in each mode. The path check rejects all six such images. Editing only the elected path row preserves both names in all six. Independent section and program-header decoding agree. Both constructions use the same placement and cleanup. [Wire-level comparison](occurrence-image/Trace.lean) · [Source fixture](fixtures.json).

The ordinary chooser has alternatives. With the original first name `_start`, both selected native 75e and interpreted trial `2f449dc96` output 67,097 bytes and the program exits 53 in both modes. With the original first name `libsample.so`, 75e refuses and preserves the destination. The trial writes 132,489 bytes, retains that earlier name, reports the requested last name and path, and executes with status 53 in both modes. This distinguishes a failure at the typed writer from a failure of the public command. With both RPATH and RUNPATH present, the source role can require a second path write. [One- and two-occurrence laws](../last-role/path-occurrence-law/README.md).

## Replay

Run on AArch64 GNU/Linux with Python 3 and the pinned binaries. The byte-bound archive contains four inputs and one called provider; the case-77 original is `0b0cbd82…`. The duplicate is made by shifting the active DYNAMIC entries down one native row in their original spare space and assigning the first SONAME the existing `sampled` string index. The provider DSO pair comes from 06150a0e0, and the marked case carries the same named NixOS cache payload as the last-role control. [Fixture digests](fixtures.json) · [Original case-77 generator](../../typed/replay.py)

```sh
python3 -B replay.py --editor EDITOR --validator SELECTED_3E > observed.json
python3 -B replay.py --lean SDK/bin/lean --lib FLAT_PRODUCT --validator SELECTED_3E > observed-vm.json
```

The VM driver invokes the normal text flag handler with `runFlags args false`. Both native editors run their actual CLI. The selected validator SHA begins `2c06f848`; the upstream executable SHA begins `48efde6a`. The runner checks original hashes, source immutability, existing destination mode 0751 and the three original sentinel bytes on each refusal. On published ELF files it runs the selected validator, independently decodes SHT_DYNAMIC/sh_link and PT_DYNAMIC/mapped DT_STRTAB, hashes the named SHT_NOTE payload, and reopens or executes each image. The finite observations use coherent linked and mapped roles. They cover these literal operands and these two loading contexts.

Results include the intermediate VM with Flags SHA `d8cf3c7f`, which had the same outcomes as 24cb1f87. The compressed patches reconstruct the historical provisional and intermediate product sources relative to 24cb1f87. Neither is needed to replay the final candidate. The final VM product sources match that revision. The test-only child is 5a33eca5. No candidate native build was made for this comparison.
