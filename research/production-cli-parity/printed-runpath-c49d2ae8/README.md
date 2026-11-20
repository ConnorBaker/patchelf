# Ordinary path observations on c49d2ae8

**The upstream property regression blocks promotion.** Upstream passed 64, failed one and skipped nine. The local suite passed 79 and skipped one. All other whole-suite verdicts, the earlier 52 compositions and the ABI and foreign-print controls agreed with 1c9bcc72. On seed 20261119 the property check produced 24 successes, one failure and six skips over 31 attempts. [Whole suites](receipt.json.gz) · [Official failure and preceding commands](case31/property.log)

The real failing intermediate is a GNU gold AArch64 PIE. Replacing a dependency, setting the interpreter, and shrinking the path succeeded. Setting a long search path then returned `short spelling requires bounded supported non-version consumers` and preserved an existing destination. On this exact intermediate and operand, upstream and 1c9bcc72 both produced the requested path. Both emitted programs printed 42 with the retained fixture providers. The failure diagnostic records the last observed refusal in normal dispatch. It does not establish which source condition first excludes the intended realization. [Exact input, operand and three writer observations](case31/observed.json)

For a source-identical replay, run the following in a fresh directory with absolute paths for the packet and each editor. The linker produced identical bytes for both libraries on this case. The original command's temporary directory has disappeared; the explicit provider path supplies its original libraries during the independent guest check. [Preserved intermediate](case31/app.gz) · [Preserved provider](case31/libdep.so.0.gz)

```sh
gzip -dc "$packet/case31/app.gz" > app
gzip -dc "$packet/case31/libdep.so.0.gz" > libdep.so.0
ln -s libdep.so.0 renamed.so.0
ln -s libdep.so.0 libextra.so.0
chmod +x app
request=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["operand"])' "$packet/case31/observed.json")
printf '%s' 'existing destination' > edited
chmod +x edited
"$editor" --set-rpath "$request" --output edited app
# After a successful edit
"$editor" --print-rpath edited
LD_LIBRARY_PATH="$PWD" ./edited
```

On 24 deliberately wrong sources, the counted setter located an existing second copy of the requested operand. Each command changed exactly one byte of the linked path index, at file offset 65320 or 65400. The selected operand moved from file offset 585 to 592, 594, or 635 according to its length. The second 24 inputs already selected the correct copy and all produced identical files. All 48 native glibc observations had the requested mode and C string and the original exported stub returned normally. [Input, index, changed bytes and native observations](controls.json.gz) · [True and decoy construction](../printed-runpath-f646ffeb/README.md)

The mapped pool continued to hold the wrong post-NUL suffix on all 24 repaired decoys. The previous revision retained it on 16 of these inputs. Thus the new realization can satisfy both the requested counted linked slot and the requested loader-visible path by changing one index, even when the complete physical byte observations of the two roles differ. [Raw native reads and section indices](controls.json.gz) · [Predecessor observations](../printed-runpath-1c9bcc72/README.md)

On the four original sorted sources, every record for first edits, repeats, both OSABI orders, both print orders, invalid OSABI, and separate-debug versus live NOBITS matched 1c9bcc72, including the emitted hashes. All 24 first edits and repeats satisfied the requested path, and 16 of each also retained the full counted bytes at the mapped address. Four interpreted Patchelf.Main runs matched the linked process. The Nix 24-case matrix, separate native instruction reads and six constructive interventions gave the same bytes and observations as the predecessor. Those code reads still distinguish edits to the old string pool from independent read-only data. The executable SHA-256 was `f9b957202bd4153eeee0aa0262b16a6928a8021a1122dee6dbe39876d2f59090` for `c49d2ae8d80fc98997c3c8bd7f715349225cf8c5`. [Full controls](controls.json.gz) · [Unchanged runners](../printed-runpath-f646ffeb/README.md) · [Nix methodology](../runtime-path-stop/nix-path-cleanup/ordinary-ba409658/README.md)
