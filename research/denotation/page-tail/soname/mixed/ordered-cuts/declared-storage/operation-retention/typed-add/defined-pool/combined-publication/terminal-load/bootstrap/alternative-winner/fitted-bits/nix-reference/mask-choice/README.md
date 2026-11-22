# Which masked bytes can erase a registered Nix reference?

For the GNU last-31 fixture, the old first byte of the registered hash is `s` (115). Scrubbing the path proposes `X` (88). Preserving only mask `0x7f` leaves the high bit free. The earlier formula copied that bit from 88, which also has it clear, and returned 115. It preserved the package read **and the unwanted Nix edge**. Setting the free bit gives 243. The actual fitting writer published this byte, the package still read 115 under mask 127 and returned 42, and its registered Nix output had no libseccomp reference. [Earlier fitted-bit law](../../Bits.lean) · [Original GNU package, byte geometry and obligations](../README.md) · [Exact output hashes and registrations](results.json.gz).

For a single adjustable byte with value `old`, a package observes `value &&& mask`. To break this particular 32-byte match while keeping its next 31 bytes fixed, the first byte must differ. These two equations have a solution exactly when `mask ≠ 255`. A representative is `old ^^^ ~~~mask`, which flips the unobserved bits. Changing fewer bits or preserving the original scrub preference would be additional objectives. The kernel proof uses the ordinary UInt8-to-BitVec coercion, masked bit equality, XOR cancellation and complement injectivity. The complete `feasible` theorem uses only `propext`, `Classical.choice` and `Quot.sound`. An initial `bv_decide` version introduced a native evaluation axiom and was discarded. [Constructive equation and converse](Clean.lean).

The fixed package fixture makes the distinction measurable across **all 256 masks**. For each of the 255 non-full masks we invoked the actual `15113183` `writeVersionMode`, `pathOrNeededBytes` and `commitPrepared`, with an elected masked read at VA 456 and an independent fixed suffix read at VAs 457–487. Each destination differed from the full-byte output at exactly one file byte. For every destination the native process reopened the ELF, called the named export, checked its masked operand and all 31 subsequent bytes, and observed RUNPATH `x` through glibc. The Nix NAR scanner found no libseccomp edge in any of these 255 files. For the full mask the constructor refused before creating a destination. Six real output registrations independently checked representative scanner results, with the installed libseccomp path an explicit derivation input. [Actual evaluator substitution](prepare.py) · [All native observations and registration checks](replay.py) · [Results](results.json.gz).

| Original and request | Publication | Registered libseccomp edge |
| --- | --- | --- |
| Last-31, earlier fitted preference, mask 127 | 115, permitted package read | Present |
| Last-31, derived mask 127 | 243, same package read | Absent |
| Last-31, derived mask 191 | 51, same package read | Absent |
| Last-31, derived mask 255 | Refuses, no different available byte | Original edge present |
| Same source with another complete hash in its retained file trailer, mask 127 | 243, same package read | Present |
| Linked exported name requires the entire hash, mask 127 | Elected source read conflicts, no destination | Original edge present |

The theorem concerns one identified file window. A single occurrence originally does not establish absence of all occurrences in a changed file. The independent overlapping-window package fixes 31 bytes on either side of the operand. At mask 191, its only other legal byte is 51. This breaks the old match and creates one 31 bytes earlier. The same mask works on the last-31 fixture tested here, where the other bytes differ. The appended-copy control separately catches a reference surviving outside the edited area. A linked exported symbol requiring a contiguous full hash also rules out global removal while that symbol spelling remains enrolled. The original package does not need libseccomp in the tested loader context. [Overlapping-window package](../package-observer/README.md#overlapping-hash-windows) · [Source and publication scope](../README.md).

This comparison adds 35 experimental Lean lines, including the executable choice and proofs. The writer substitution adds five net expression lines and one import to the existing comparison before the batch test entry. It changes no production source or native binary. The public file action for the proposed data was executed on the frozen research implementation. A source-driven ordinary chooser for arbitrary masks, placements, package contexts and NAR layouts remains open.

## Replay

The script accepts the 148-module VM pinned by the existing ordinary-source manifest, the Lean 4.29.1 SDK bin directory, and the pinned Nix scanner. The test run recovered all 592 exact archived facet hashes from a later warm VM by reusing 137 modules and rebuilding eleven. The earlier full 151131 VM also works. The `--register` option requires a Nix daemon with the fixture's actual store candidate installed. The scanner, package, and glibc comparisons run without that option. [Original VM producer](../../ordinary-source/base.py) · [Warm recovery](recover.py) · [Nix reference scanner](../README.md#replay-and-scope).

```sh
python3 replay.py "$FLAT_VM" "$SDK_BIN" "$NIX_SCANNER" --register
```
