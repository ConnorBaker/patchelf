# When the first common index loses a retained byte

At baseline `29ab65ee9`, `Site.choose` is complete for finding a common C-string index representable in the selected word. It is incomplete for finding a common index compatible with a retained source observation. One real RPATH value word demonstrates the difference.

An AArch64 executable has one RPATH row. Its original code is 72. Both the linked and mapped readers decode the requested one-byte string `Z` at codes 73 and 328. The code 73 is a suffix inside the original string. The selected value field is an eight-byte little-endian word at file offset 64,944. An independent retained query calls the production `StoredNeeded.fetch ⟨64944,1⟩` on the original and on each emission. The row tag is already 15, so this request changes exactly one value field.

| Original and resource | First common code 73 | Later common code 328 |
|---|---|---|
| Ordinary, disjoint section ranges | Baseline constructor succeeds. File byte 64,944 changes from 72 to 73. | All baseline `Enabled` premises pass. File byte 64,945 changes from 0 to 1. |
| Same original with its low byte enrolled as an extra retained read | The query returns 73 and its license fails. | The query still returns 72 and its license passes. |
| Linked string table extended through the original value’s low byte | Built-in whole-pool frame now refuses code 73. The package driver returns 1 and retains the destination sentinel. | The built-in frame and **all** `Enabled` premises pass. Reopening the emitted bytes through both actual readers yields the complete requested rows. |

For the last row, only the linked STRTAB section’s size was changed. There are now 14 overlapping pairs of nonempty, file-backed sections, compared with zero on the original ordinary executable. This control refutes completeness on the implemented reader/resource profile. It makes no claim of structural ELF validity or of a working loader for the overlapping source. The disjoint-section control uses an independent enrolled byte. Four-tag readback alone does not promise preservation of that byte.

`outputs.json` binds every source and complete returned or independently emitted buffer. The later output is computed by the actual plan and emitter on original rights and the supplied common code. Baseline `construct` returns the first ordinary output and declines the overlapping original. Its only promised observations are the fresh ordered linked and runtime four-tag readings plus the effective requested RPATH. The raw byte check and wire interval census here are independent observations.

The scalar controls in `Scalar.lean` use pinned Lean 4.29.1. They check first-hit suffix selection, preference for a suitable existing index, an empty request at two NULs, empty or unterminated pools, an impossible embedded NUL, and a matching code at 256 outside a one-byte bound. Encoding 328 as two bytes gives `[72,1]` little-endian and `[1,72]` big-endian. The scalar old-index preference can return an out-of-width natural supplied by hand. Actual package construction takes its old code from the decoded source cell. The product's `@[csimp] Site.choose_eq_chooseImpl` identifies the range iterator with the mathematical list search on all arguments.

The original search is at `lean/Patchelf/Elf/StoredNeeded.lean:60–92`, and endian encoding/decoding at lines 325–347. The old-index override, original frame and downstream license are in `29ab65ee9:.../stored-index/Stored.lean` lines 7–15, 32–52 and 65–72. Availability of a name in another row is relevant only if both elected pools decode it at a single common representable index. A different original row’s tag/value is not an alternate final-row destination within this operation.

## Reproduction

Run `python3 replay.py SDK_BIN PACKAGE_TIER PRODUCT_TIER`, using the predecessor package prefix and the 17-module product lower documented in [the package replay](../../README.md). The script reconstitutes and strictly compiles the exact archived baseline, checks the 25 source/interface SHA pairs, invokes both actual package commands, exercises the scalar controls, tests the original and fresh readers and compares all output digests. It uses a new temporary directory and leaves the stored inputs unchanged.

The seed was built with Ubuntu AArch64 GCC 13.3.0 from `int main(void){return 0;}`, using `cc -xc - -o seed -Wl,--disable-new-dtags,-rpath,PATH` where PATH is 300 lowercase q characters. Its gzip copy makes the byte-level controls reproducible without matching local linker defaults. `fixtures.py` verifies the seed SHA, follows its dynamic section's link and applies the two common-suffix edits and the independent section-size mutation.
