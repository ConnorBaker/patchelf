# Malformed NOTE tails and resolution-cache construction

Production `74ceefd79c8c81e2f95967e37b4f64eca188db3d` repairs local case 59. A valid package-search path shares its byte pool with a deliberately unrelated PT_NOTE. Moving the NOTE virtual address by one byte causes its first header to claim an impossibly long name. The proposed glibc reader ends that segment and tries the next program header. The edf21a1 Lean command refused before adding a cache; the 74ceefd command succeeds. Two independently varied unrelated descriptor sizes give the same result. Each successful combined command produces exactly one runtime-elected, properly terminated 107-byte descriptor on this fixture. Aligned controls retain their original output hashes. Inputs and existing destinations on refusal are checked separately. [Reproducer](case59.py) · [Exact outputs](case59.json) · [Source of the proposed loader](https://github.com/NixOS/nixpkgs/blob/77d4a63b9e7da072f348d1fdf10e76178f5e4317/pkgs/development/libraries/glibc/ldcache.patch)

The segment reader retains all physical records from the bounded prefix and continues with the next PT_NOTE. A first matching bounded record with invalid descriptor contents is still an elected physical candidate. The proposed loader stops on that invalid descriptor. In contrast, an overflowing record header stops only its segment, so the valid record in the next PT_NOTE remains effective. Actual big-endian PPC64 readback verifies physical offsets for both cases. The Lean proof derives the retained prefix for every cursor and prior accumulator when the header is truncated or either decoded extent exceeds the input. Five examples vary the ordering of valid and corrupt records, and whether supported page sizes agree on their physical location. [Proof and examples](Segment.lean) · [PPC64 results](physical.json) · [Axioms](axioms.txt) · [Kernel replay](kernel.txt)

New cache construction now reads the candidate through the output ELF header, program table and page interpretation. Returning from this construction requires a single elected record at the constructed offset containing the requested descriptor bytes. This check covers newly created caches. Named existing-note idempotence and warning/no-cache outcomes have separate rules. It establishes a successful-result obligation, with the input/resource coverage of construction still open. Direct checks concern the proposed glibc reader and tracked page sizes. [Segment reader](../../../../lean/Patchelf/Elf/ClassCacheNotes.lean) · [Construction](../../../../lean/Patchelf/Elf/ResolutionCache.lean) · [Existing-cache rules](../../../../lean/Patchelf/Elf/ResolutionCacheIO.lean)

The native CLI built from empty project and Cli build directories using Lean 4.29.1 has SHA-256 `e513771425f1946848a7cd04139fe72fca3b988ba9333fd71909a141e57e2bf8`. This revision also includes the separately reviewed derived equality of dynamic tags. Local case 59 passed through its unmodified shell entry. The 16 original mapped-note control groups replay with the revised malformed-segment expectation; the executable page and reached foreign-action proofs also passed the kernel. Upstream and local whole-suite outcomes have separate records. [Physical cases](physical.json) · [Case generator and ABI probes](../mapped/notes.py)

With the matching SDK on PATH and the production project built, replay from this directory.

```sh
python3 case59.py "$PRODUCTION" "$EDF_BINARY"
python3 ../mapped/notes.py --stop-segment --candidate "$PRODUCTION/lean/.lake/build/bin/patchelf" \
  --previous "$PRE_GUARD_68" --oracle "$UPSTREAM" --production "$PRODUCTION" \
  --fixture "$PRODUCTION/tests/endianness/ppc64/main"
(cd "$PRODUCTION/lean" && lake env lean -DwarningAsError=true "$EVIDENCE/Segment.lean")
```
