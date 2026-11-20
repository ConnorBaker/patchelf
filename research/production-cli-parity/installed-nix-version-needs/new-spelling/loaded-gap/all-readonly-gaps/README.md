# Every unowned file byte in the first read-only LOAD of the installed Nix CLI

The first read-only LOAD covers `[0, 1770580)`. Six file intervals remain after subtracting the ELF header, PHT, SHT, every nonempty file-backed section and every other nonempty program payload. The intervals contain 20 bytes in all. The test marks every one, including offsets 852–855 of the earlier single-byte experiment. [Interval derivation](gaps.py) · [Coordinates, marker values and input hashes](observations.json)

On `d18b3f3f`, `parseImage` yields the same complete typed `ElfFile` for the original and marked file, and both `parse` calls validate and return equal `.elf` values. Changing byte 856 in the marked file, immediately inside `.dynsym`, changes both typed values while both checked parses still succeed. The comparator derives decidable equality for the actual ELF representation and compares its complete fields. [Comparator](CompareImages.lean) · [Results](typed-results.txt)

Both editors accepted the same fitting RUNPATH request on the marked file. The d18 output preserved all 20 markers and changed 673 bytes. The 9e output cleared all 20 and changed 693 bytes. It is byte-identical to 9e’s output from the original unmarked source. Both outputs have the requested search path, load libnixstore from the new directory, and return the expected dummy-store response. Nix’s actual reference scanner finds the old provider on the marked input and drops it on each output. [Native and scanner results](observations.json)

A separate observer reads each position in the running executable through the actual read-only LOAD. Each invocation also verifies the package operation. It uses the unchanged constructor from the [single-byte control](../observe.c). [Process-image replay](mapped.py) · [Loaded bytes](process.json)

This finite example separates the typed projection from preserved file bytes. It supports a source-relative write for this edit even when whole-file re-encoding would clear the gaps. It covers these six gaps in this installed executable and its fixed LOAD mapping.

Run the controls with the independently frozen executables, original provider DSO, Nix scanner and the same fitting request. `PRODUCT_D18` is the built d18 Lean directory. Each output directory must be new.

```sh
python3 evaluate.py --cli "$NIX" --request "$CLI_REQUEST" --prior "$NINE_E" --current "$D18" \
  --provider "$LIBNIXSTORE" --scanner "$SCAN" --out "$OUT"
cc -std=c11 -Wall -Wextra -Werror -fPIC -shared ../observe.c -o "$OUT/observer.so"
python3 mapped.py "$OUT" "$OUT/observer.so"
export LEAN_PATH="$PRODUCT_D18/.lake/build/lib/lean"
"$SDK/bin/lean" -j1 -DwarningAsError=true --run CompareImages.lean "$NIX" "$OUT/marked" true
"$SDK/bin/lean" -j1 -DwarningAsError=true --run CompareImages.lean "$OUT/marked" "$OUT/neighbor" false
```
