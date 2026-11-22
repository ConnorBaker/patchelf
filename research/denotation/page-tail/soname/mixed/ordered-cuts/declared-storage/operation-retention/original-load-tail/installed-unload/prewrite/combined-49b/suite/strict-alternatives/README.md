# Where the four earlier successful commands change mapped bytes

All four original files are admitted by the selected e3ba initial-tail reader. All four outputs formerly published by 92d fail its `retain` check in **both** the Linux-main and glibc-opened 4 KiB activations. The failures divide into three different placement conflicts. The two errors from `advanceNeededPool` report the *last* ADD candidate's refusal.

| First failing test command | Source-enrolled observation on 92d's published bytes | Alternative realizing the same request |
|---|---|---|
| 56, add `zz,aa,zz` | Five bytes in 64 dormant DYNAMIC bytes change to active tag 0x6ffffff9/value 4. The eight-byte LOAD surplus stays equal. | Include DYNAMIC and the linked string pool in the existing growth mask. Actual ADD returns 199,600 bytes and prints `aa, zz, libc.so.6`. |
| 59, long RUNPATH plus ADD libc | All dormant bytes stay equal. Eight zero bytes in the original RW LOAD surplus now read from the owned `.comment` beginning `GCC: (`. | Keep the already separate LOAD for the new pool. Restore the original RW LOAD file/memory sizes 640/648 instead of 67,011/67,011. Both the file PT_NOTE and the compiled `dl_iterate_phdr` reader see the original empty descriptor. The old path spelling disappears. |
| 60, SONAME, FORCE, DEBUG and NODEFLIB | Two bytes in the 48-byte dormant span become RPATH tag 15 and value 106; the LOAD surplus stays equal. | Place the complete requested rows and pool together, preserving the two RPATHs in order, printed `/earlier`, SONAME `changed`, DEBUG and FLAGS_1.NODEFLIB. SONAME+FORCE alone already succeeds on e3ba. |
| 61, add libc on widened PT_DYNAMIC | The linked 80-byte suffix stays equal. A mapped 1,821-byte suffix includes SHT[4].sh_size and SHT[8].sh_size. Two visible bytes change 13→24 and 192→128. | Keep active DYNAMIC at its original VA. Move the typed SHT from offset 66,272 to 67,760, preserve its old 960 backing bytes and redirect e_shoff. The ordinary command returns 68,720 bytes. Its live glibc reader gives `[47, [[1,"libc.so.6"],[29,"/old"]]]`. |

The optional patch at `45bb008ae25e5f0c88af2d69c4a7353efe6f222c` is a feasibility test on e3ba, +74/−4 physical lines in Flags; the matched Main cone is 147 modules, 34,907 lines and 347 import edges. The four successes are the first failing members of four scripts. The full native suites and the four *installed* FORCE refusals belong to the separate [baseline comparison](../README.md). No trial native was built.

## Earlier selection at the actual writer

A smaller trial at `b7d5e02535663dbdb275a6f6384665fdbb2e8f55` uses +37/−6 in Flags. Its matched Main is 34,868 physical lines, 147 modules and 347 edges, 39 fewer lines than the terminal trial. Both use the same typed SHT placement and opaque-payload check. The direct choice removes the added terminal LOAD-restoration procedure, parsed intermediate ELF, table reconstruction and post-hoc reader checks. The shipping `flagBytes` definition remains exactly e3ba's.

* Case 59. For the compound path stage, try the existing original LOAD-tail repair on its usual candidate before electing the already available separate-pool placement. This adds one acquisition on the current file at that stage. The normal path consumer now retains the actual OBS note, performs its normal old-path cleanup and feeds that result to the existing ADD. No LOAD extents need retrospective editing. Final SHA starts `8728768e`.
* Case 60. The unchanged SONAME already needs no allocation, so it keeps its normal identity route. For a changed SONAME, inspect the *original active rows* for the requested yet-absent DEBUG or FLAGS_1 tag. If a subsequent operation will insert such a row, first try the shared DYNAMIC+pool placement. If this fails, try the prior SONAME candidates. This avoids reconstructing the final compound result from a partial row interpretation. Final SHA starts `310a6de0`. Existing callers can omit the options argument.
* Cases 56 and 61 produce the same complete bytes on both designs. Case 56 tries the joint growth mask when the compact and pool-only alternatives have failed. Case 61 then tries the distinct section-directory carrier. The historical advance alternative remains available.

The four first-command probes re-elect every enrolled source range in both loading modes on each chosen file and exercise the same test observers. [Direct bytes and observations](direct-ordinary.txt) · [Direct patch](direct-layout.patch). The earlier path gate changes which candidates are considered before later actions. Results beyond the tested sources, diagnostic identity and the relative order of earlier speculative placements need their own checks.

## Independent clients and the selection boundary

Case 61 requires two simultaneous meanings: a newly elected section directory with the new sizes, and the old mapped bytes at the source address. The raw ordinary encoder is byte-identical to 92d on this case. The trial decodes its complete typed SHT and checks equality of its re-encoding before placing it past both input lengths. Simply redirecting e_shoff and asking the existing repair to fix the old bytes fails: they are still inside declared PT_LOAD/PT_DYNAMIC storage. Initializing that storage from the source allows the normal request, validation, cache, relocation, object and tail checks to accept. Moving just DYNAMIC+dynstr creates 153 differing mapped bytes and also fails.

An opaque OS program segment over the eight-byte e_shoff field distinguishes the two layouts. The tail reader and `checkTypedAddition` alone accept, although the declared payload changes. The actual `osPathPayloads` read detects the change. The SHT trial reuses `hasProgramPayload` and `programReadRole` to compare the opaque ranges touched by its rewrite. The new negative refuses on the aliased header. This establishes a concrete physical conflict, not impossibility for every layout.

Case 59 rejects a different tempting shortcut. Rebuilding the final rows and pool from the original ELF and running `flagBytes` can satisfy the new tail check while losing the actual OBS note header. The original script's independent reader then cannot find the note. The successful alternative preserves the previously chosen program layout and changes only the two RW LOAD extent fields. The final experimental fallbacks also check the staged file/program payloads before publishing. Their scope is finite: restoring a shorter LOAD whose extension contains a newly required read requires an independent justification. Source validity, permissions on overlapping fields, cleanup, and non-string effects of compound edits are still obligations outside the demonstrated cases.

## Replay

The [frozen first-failure operands and inputs](../first-failures.json) are reused verbatim. The script authenticates imported product interfaces against the [e3ba native ledger](../../main.json.gz), recompiles only Flags and Main, reconstructs the old four outputs with the pinned 92d executable, checks fresh initial readings, the prior script's public assertions (including live NOTE/function probes), final bytes and the opaque-header negative.

```sh
python3 replay.py --product "$PRODUCT_REPO" --sdk "$SDK/bin" \
  --flat "$E3BA_FLAT_VM" --old-editor "$SELECTED_92D_NATIVE"
```

Append `--direct` to replay the smaller placement selection. The flat prefix contains root-relative `Patchelf/` and `Cli/` module paths. The 92d SHA is given in the parent receipt. [Original per-span readings](original-reads.txt) · [Actual returned files and suite observations](ordinary.txt) · [Complete optional product patch](suite-layout.patch)
