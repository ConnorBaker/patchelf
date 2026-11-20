# Cache-check order for foreign dependency replacement

On production `136f2c8e`, explicit nonempty replacement lists cause runtime election before stored/fitted alternatives are tried. A source with both a section named `.note.nixos.ldcache` and an inaccessible `DT_VERSYM` reports the election error. Its cache reader alone reports the named-section error. Moving that read before election changes the native diagnostic. The mapped unnamed NixOS NOTE and the named section exercise two distinct errors. [Source-stage probe](Cases.lean) · [Native command and publication receipts](receipt.json)

A pure call with an empty replacement list on the cached source returns the cache error. The normal command with an absent removal and no replacements bypasses that call and publishes the original bytes. Both an identity substitution and a request for a missing original name are explicit replacements and fail on this source. On the cache-free source, both publish the original. Replacing an existing name with the empty string produces a changed output. These are finite observations of the baseline.

The separate byte-pair tests invoke the actual production `publishPathOrNeeded` with only an output flag. Changed pairs check the original first and the proposed destination second. Equal pairs bypass both cache reads, even for an invalid six-byte input. The full command rejects that short input earlier. The probe pairs are supplied independently of the writer; they establish diagnostic order and branch behavior at publication. The native argv cases exercise the whole path. No candidate-search counterexample is inferred from the pairs.

From a clean production checkout, build the native editor with Lean 4.29.1: `cd lean && lake build patchelf`. Run the following in this package with a fresh output directory. The script checks the exact production revision, compiler, original inputs, return codes, diagnostics, sentinel or output bytes, and the 36 independent publication results. It records the binary hash separately so an independently built executable can be compared.

```sh
python3 run.py NEW_OUTPUT /path/to/production/lean/.lake/build/bin/patchelf ../../loaded-version-world.tar.gz /path/to/lean-4.29.1/bin/lean /path/to/production
```
