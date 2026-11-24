# First SONAME with a reader of the original DYNAMIC table

A GNU shared library starts with no SONAME and a DT_NEEDED in its first DYNAMIC row. It reopens its own file and checks thirteen bytes at the compiled-in original offset, including the dependency index. A genuine ELF object can also declare those bytes. With this declaration the previous ordinary command refused every tested first SONAME. The shared insertion command succeeds, gives the loader the requested name and preserves all thirteen bytes. The linked library reports status 1 after each edit. [Package code](../package.c) · [Ordinary command and running checks](cases.py) · [Recorded results](results.log)

The insertion chooser retains a successful head placement. If head placement fails, the existing stopped-table splice can put an absent singleton name immediately before the original terminator and copy that terminator into the spare row. The same chooser and `Prepended` relation now serve SONAME, RPATH and RUNPATH. The ordinary SONAME entry still checks the elected SONAME on its final bytes. It edits the existing name if present. NEEDED continues to use head insertion for its ordered list of names. The original equality on successful path insertions is available under its original declaration names. [Source delta](command.patch) · [Ordinary dispatch](../../../../../editor/Main.lean)

| Declared original reader | Earlier Lean | Shared insertion | Original-offset guest after new edit |
|---|---|---|---|
| Only the privately compiled file read | Successful head | Identical head output | 0 |
| Thirteen bytes of the first DYNAMIC row | Refusal | Successful terminal insertion | 1 |
| First eight bytes of the original terminator | Refusal | Same refusal and intact destination | No output |
| Entire stopped original table, including the terminator | Refusal | Same refusal and intact destination | No output |

Each row was tried with four names: a resident spelling `/old/search`, the empty string, a fresh library name and a 256-byte name. The empty result is an actual DT_SONAME row even though the query prints zero bytes. Changing it subsequently leaves one SONAME. Every successful edit was repeated and compared byte for byte. Adding `--print-soname --print-needed` yielded the old SONAME and the output dependencies and preserved the same output file. With the entire table declared, a growing string required different pool metadata. The first refusal then arose during pool placement. Earlier and candidate commands retained the same diagnostics. The C++ reference accepted all sixteen cases, printed the requested names and produced status 0 in this private file reader on the ordinary unflagged commands. [Source and error-order checks](cases.py) · [Reference SONAME reader and writer](https://github.com/NixOS/patchelf/blob/2b4b49d36/src/patchelf.cc#L1630-L1695)

This evidence concerns ordinary SONAME setting. The unregistered row explicitly demonstrates why a public flag promising old section storage has a wider contract. On an incomplete `--set-soname` argument alone both Lean commands retain their original diagnostic, which differs from upstream's missing-argument message. [Comparison](results.log) · [Original no-clobber counterexample](../trial/README.md)

A separate glibc client with two resident providers tests what the new name means to a consumer: reversing provider order changes which implementation the caller reaches. [Resident providers and linked caller](loader/README.md)

## Using the same files for SONAME and cache construction

The GNU build-id variant adds a 36-byte NOTE to the DSO with the declared first-row object. The old and new Lean commands produce byte-identical cached versions of this original file. We also build a cache with the C++ reference. Every editor then receives the same three inputs: the original, the Lean-cached DSO and the C++-cached DSO. Each input receives SONAME alone and SONAME with cache construction in both argv orders. The candidate passes all nine. The two combined orders emit identical bytes. The old command refuses all nine and preserves the destination. The candidate retains the package’s result 1 and its dependencies. A fresh glibc process reads the cache via `dl_iterate_phdr`; the named NOTE section supplies the same descriptor. Both original dependencies have deferred search through `/old/search`. Bare SONAME on the uncached input leaves the note absent. [Package, note readers and comparison](cache.py) · [All inputs and results](cache.log)

The reference succeeds on the original and its own cache. On the Lean-cached input all three C++ requests refuse during PT_NOTE normalization. The named build-id section is at file offset 568. The cache writer copies the same 36 bytes to the first record of PT_NOTE at 197168, where no NOTE section starts. Both Lean releases produced this layout before any SONAME change. An independent control redirects the build-id section address and offset to that existing record; the descriptor and package status remain the same. C++ now succeeds on the ordinary SONAME edit. Adding its no-clobber flag keeps the package’s original DYNAMIC reading too. This control tests the reason for refusal on one source. A general relocation rule also needs to account for consumers of the original section header. [C++ normalization](https://github.com/NixOS/patchelf/blob/2b4b49d36/src/patchelf.cc#L1276-L1293) · [Lean NOTE writer](../../../../../editor/Editor/ResolutionNote.lean) · [Source control](cache.py)

## Cost and replay

The patch changes two existing public call sites without adding a line to Main. The DYNAMIC module grows from 1,353 to 1,356 physical lines, including three compatibility declarations. The ordinary project Lean total grows from 3,269 to 3,272, with 66 C and 16 Lake configuration lines in both products. This command comparison holds the preceding eleven proof statements fixed; any strengthened numeric or public statement carries its own cost. [Prior eleven-root accounting](../../../resolution-note/repeat/clear-write.json)

Build an extraction of `git archive 98216382a editor` with Lean 4.36.0-rc2 using `lake build patchelf Editor.TerminalRow Editor.SearchPath.FirstProvider` inside its editor directory. Save the baseline binary, apply `command.patch` from the extraction root, and rebuild. The baseline native SHA-256 is `cfebf972d838291d233eb63db6b91ea798e5c78c8b617eca481c9b6c144e58db` and the candidate is `5adb124afdfe1e9b4afbe4175744665dd86005413ddd37c99c78d66be934f916`. Run the following with a native AArch64 GNU toolchain and pinned upstream `2b4b49d36`.

```sh
python3 -B cases.py /path/to/baseline /path/to/candidate /path/to/upstream-patchelf
python3 -B cache.py /path/to/baseline /path/to/candidate /path/to/upstream-patchelf
```
