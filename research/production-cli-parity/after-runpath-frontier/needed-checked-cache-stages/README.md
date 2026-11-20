# Cache removal readback and the original source domain

On production `1d99b899`, cache removal rereads its output's ELF header, tables and runtime notes before returning. Three source files satisfy every original `CacheRoom` condition, including the actual owner election, yet fail one of those reads. The tests instantiate the historical proof with an actual `parse`, save the bytes returned by production `3836c527`, and evaluate the same source conditions and the actual remover on `1d99b899`. The normal replacement command on the new build also preserves an existing destination in each case. [Original proof and admission](../needed-runtime-cache-stages/CacheRoom.lean) · [current geometry and removal probe](CounterProbe.lean) · [exact inputs, outputs and diagnostics](counters.json)

| Source variation on the canonical versioned executable | What the historical remover produces | Where the new readback stops |
| --- | --- | --- |
| Change the cache PT_NOTE to PT_NULL, then place the still-named cache section at the four ELF magic bytes | The name fallback elects index 24 and the scrub writes four zeros at byte 0 | ELF identification |
| Retain the genuine runtime note. Place one 24-byte static symbol at offset 54 | Removing section 24 writes header count 27. The subsequent symbol pass reads that count at its `st_shndx` and decrements it to 26. The string-table index is also 26 | The header requires the name-table index to be strictly below the section count |
| Retain the genuine runtime note. Give the other mapped PT_NOTE a 24-byte owner and zero descriptor. Position a static symbol so its `st_shndx` reads that owner length | The symbol pass resets index 24 to zero. The next note walk then interprets bytes of the old owner as a new record header | The ELF header and tables parse. The remaining mapped note exceeds its byte extent |

The latter two cases elect the separately owned runtime cache from the original file. Their conflicts arise elsewhere in the file. Testing just the cache span against other owners misses the symbol-index writes, the ELF-header observer and the walk over the *remaining* PT_NOTE payloads. The table and note observer failures distinguish two genuine obligations on any proposed source-only theorem. [Mutation and execution procedure](counters.py)

The historical first-stage theorem promised bytes from the old removal function on its geometry. Its continuation checked the intermediate before certifying substitution. Consequently, failure of the new first-stage universal claim does not contradict historical public substitution soundness. The transported staged theorem now consumes the successful checked removal and qualifies its result as the substitution source. The ordinary branch retains its independent original-only argument. The combined proof keeps the two domains visible. The new checked stage drops `CacheRoom` from its imports. [Checked stage](../needed-cache-role-page-origin/CheckedCache.lean) · [executable admission](../needed-cache-role-page-origin/CachedWitness.lean) · [joined source catalogue](../needed-cache-role-page-origin/source-pins.json)

The staged runner and the ordinary public command still agree byte for byte on the canonical and hidden **versioned** inputs. The two **unversioned** inputs preserve their cache and fall outside the invalidating staged path. The earlier one-byte cache/EH-frame alias makes both commands refuse. On both versioned positives the original, cache-removed intermediate and final file all run successfully in the appropriate provider directory. [Five staged controls](native.json) · [fixture generation](../needed-runtime-cache-stages/controls.py)

## Reproduction

Use the separate pinned production worktrees and matching Lean 4.29.1 SDK. Build the old research imports and fixtures as described in the historical package. The same comparison only needs the new production executable and its normal imports to run the three counters. The archived old probe appends a test to the original source so it can call the private constructor of the proof-valued resource. [Historical build](../needed-runtime-cache-stages/README.md) · [test suffix](OldProbe.inc)

~~~sh
python3 counters.py --lean "$LEAN" --old-product "$PRODUCT_3836" --new-product "$PRODUCT_1D99" \
  --old-imports "$OLD_PROOF/imports" --fixture "$OLD_NATIVE/versioned/canonical/input.elf" \
  --output "$FRESH_OUTPUT"
~~~
