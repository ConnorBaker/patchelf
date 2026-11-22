# Pinned C++ elects the named pool on these dual-pool inputs

Independent normal C++ replay: upstream master `2b4b49d36b62690860414dd127f567be4f1f3208`, binary SHA256 `48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261`. The fixture recipes are precisely the two tracked scripts used by `../observations.py` at `97292122c`; their hashes are checked before execution. Five inputs are freshly regenerated in one self-removing temporary directory. No Lean/native rebuild or product/controller mutation.

| Source/request | Upstream print before SET | Runtime result | Numeric .dynamic.sh_link result | Upstream print after SET |
|---|---|---|---|---|
| pathless new29 / RIGIN | empty | RIGIN | RIGIN | RIGIN |
| pathless new30 / RIGIN | empty | RIGIN | IGIN | RIGIN |
| present same29 / RIGIN | Q | RIGIN | RIGIN | RIGIN |
| present same30 / RIGIN | QQ | RIGIN | IGIN | RIGIN |
| split-link width29 / value | Q | value | RIGIN | value |

All five SET commands exit0 and preserve the original bytes. All five existing destinations are replaced. Source printing alone leaves the original untouched; **printing with `--output DEST` copies the entire source to DEST**, replacing a sentinel even without an edit. The initial replay incorrectly asserted that printing would leave DEST alone; this failed assertion was corrected to record and independently check the actual identity copy. Nothing here treats a publication status as semantic proof.

These are **experimentally glibc-loadable inputs, not claimed gABI-conforming files**. In all five originals the section named .dynstr is SHT_STRTAB3, flags0x30 (SHF_MERGE|SHF_STRINGS, without SHF_ALLOC), VA0, file65544 and size29/30. Upstream's output retains those flags even when placing that pool in a LOAD. The gABI special-section table specifies SHF_ALLOC for .dynstr: [§3.10 special sections](https://gabi.xinuos.com/elf/03-sheader.html#special-sections). The real allocated runtime pool has been renamed .comment, another deliberate declaration divergence. These controls distinguish actual consumers and tool assumptions; they do not refute applicability restrictions justified by all-spec source validity. Section association and actual loading are separately observed.

The independent observer follows each PT_DYNAMIC's STRTAB/STRSZ through a unique file-backed LOAD for these fixtures, and separately each SHT_DYNAMIC's numeric sh_link and declared string-table extent. A third read uses the section actually named .dynstr. It bounds-checks string indices/NULs. This is a finite direct-file-backed reading, not a replacement for the production Linux page mapper on arbitrary overlapping/zero-fill inputs. Runtime and numeric-linked meanings agree in all five originals; the *named* pool differs. Every reported path finishes at a first NUL inside its own declared pool. For same30, both readers select the *same physical dynamic row* ordinal1/file65248: bytes `1d000000000000001e00000000000000` (tag29/index30). Its numeric sh_link reindexes3→1 but continues to refer to the original allocated runtime pool, now named .comment at file512/size35. Index30 reads IGIN through NUL546. Runtime STRTAB instead reads relocated pool file132272/size36, where index30 reads RIGIN through NUL132307. This is neither an alternative dynamic row nor an out-of-bounds/unterminated string. Split29 sh_link13→10 still selects .linked_names, whose independent bytes retain RIGIN at index29. Full row and pool coordinates/hex appear in role_reads; readelf output is captured alongside each emitted file.

The width30 outputs have runtime STRSZ36 but the numeric-linked pool remains35 bytes; index30 denotes IGIN through that independent pool. The width29 split-link output retains index29's RIGIN through its old linked pool while runtime/named storage denotes value.

All originals load and `value()` returns37 when their authentic provider is first loaded by absolute path with RTLD_GLOBAL (necessary to compare the pathless originals without assuming a default search directory). With an explicitly injected LD_LIBRARY_PATH=$WORK, all five originals also load and return37. Every output fails loading under that same library path, with no override, **and with that same authentic provider preloaded**, searching for Q-filled dependency names. The old runtime NEEDED libpkgdep.so becomes fourteen/fifteen Q bytes. Those bytes come from the fake named pool. This is a retained dependency failure, separate from the requested runtime RUNPATH success; all raw observations and diagnostics are in results.json.gz. No ABI validity or complete loader-safety conclusion is inferred.

Source confirmation: `src/patchelf.cc:1809–1822` explicitly obtains .dynamic and .dynstr by name and comments that DT_STRTAB is assumed to correspond to .dynstr. At lines1941–1969 the named pool grows by the request length+NUL and the path index is its old declared size. Thus upstream behavior does not enforce agreement of independently elected runtime/numeric pools. A named-pool validity guard may be an honest source-validity/supported-profile restriction; these C++ successes do **not** establish that it is universally necessary, nor justify dropping linked/runtime retained observations. Conversely, upstream's numerical success here is no compatibility evidence for preserving those meanings. The earlier Lean width29 default-validation counterexample remains its own fact; it is not reclassified by this C++ result.

## Replay

On AArch64 Linux with cc/GNU ld/objcopy and Python:

```
python3 -B replay.py /absolute/pinned/reference-patchelf --output /absolute/report.json
```

For independent readelf/raw-file inspection before automatic cleanup, import with runpy and call `execute(Path(editor), inspect=callback)`. The callback receives the private work directory containing `same30`, `same30.edited`, etc.; it may inspect or copy by value, and runs before the TemporaryDirectory is removed. No shared lease or persistent scratch is required.

The script asserts the binary and tracked recipe hashes, all five requested runtime spellings, the discriminating numeric-linked spellings, original nonmutation, printing's identity copy and all five original/edited glibc outcomes. No research compilation, network, golden generated ELF blobs or persistent workspace is required. `provenance.json` records tool versions and source hashes. Commands in the receipt replace only the temporary root with `$WORK`; no environment values are recorded. The upstream official suite tally is unchanged.
