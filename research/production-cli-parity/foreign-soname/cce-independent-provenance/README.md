# Independent frozen cce725c4 source and build review

Reviewed source `cce725c43eee49df94334af6e4cbfd08a6ac00fe` and executable SHA256 `6bac92f88244089447f354a1f4961ef95422b62010c07eb073695879becfa685`, frozen at `/tmp/patchelf-soname-cce-frozen` before this audit. This receipt does not cover subsequent development trees or binaries. No runtime suite or cold compiler build was duplicated here; new runtime/suite evidence must name this executable separately from held756.

## Compiler and parent closure

All199 tracked files under lean equal their exact Git blobs. Independent comparison with reconstructed756 identifies seven changed source roots; the complete reverse import set computed from actual compiler importArts is exactly31 modules, matching the pre-build deletion manifest. Each is actually built in the successful195-job log, has a fresh compiler record pointing at the frozen cce source, and uses the pinned4.29.1 compiler. All67 retained modules have identical compiler trace inputs and full extant output facets to the reconstructed parent. The review pins674 module output facets and checks all5,160 actual setup-bound imported facet occurrences against the coherent selected artifacts. All10 extant Cli facets, including the6 explicit import facets, match trusted136f2c8e. The shared FFI archive, C source, Lake configuration/manifest/toolchain and root version include match the parent; compiler executable SHA is recorded. This is a project/Cli binding audit with the established pinned SDK, not a fresh independent rebuild or fresh audit of every vendored SDK source.

The parent is the separately reviewed [reconstructed756](../held756-provenance/README.md), seal `e7f42e382edb3be975b8726d69a6018babfd4e615122f39d6fd253a5a0ddb606`. Its original full-clean public artifacts/executable were preserved, but original Flags/Main compiler traces had already become successor-bound. The corrected three-module reverse reconstruction supplied coherent provenance; this cce review does not retroactively turn the post-freeze756 traces into original records. No mixed build was found in this frozen cce world. Immediate public artifact equality was never used to exempt any cce reverse dependent.

## Actual code changes

Against136, the seven-file diff adds246/removes43 lines. The new ClassSoname112-line module is reached by the normal Flags branch; it is not an unconsumed prototype. At ClassSoname17–24 it selects named DYNAMIC+its linked pool and independently mapped runtime DYNAMIC+its pool. Stored replacement chooses each role's own existing spelling, updates the last SONAME (or shifts/prepends when absent), and calls the existing licensed word emitter (28–53). Source split-table allocation can change only the linked section's offset after source geometry/non-SONAME row/pool checks, with other observed file spans protected (58–85). Allocation then reuses insertDynamicString, and actual final role interpretation plus runtime relocation retention is checked (91–111). This is executable checked construction; the module contains no new universal public source-success theorem.

The source profile is explicit: sonameRoles18 refuses Linux-i386 rounded-page interpretation; non-idempotent stored/allocation SONAME changes therefore require direct mapping. Named sections, source pool binding, fixed licensed row resources, common meanings for allocation and existing allocator resources remain restrictions. They are not general ELF validity or all-foreign support. Last SONAME, absent vs present empty, and ordered non-SONAME references are actual meanings used by this implementation.

The raw operand change is real in both routes: FlagArgs25–27 and128–130 retain SONAME bytes using the existing argv/file-byte mechanism; Flags112–123 updates the typed route and Flags380–447 consumes them in the foreign route. The latter plans reserve text for grouped operations, performs SONAME, optional interpreter/path, removal, replacement and addition, then reaches the existing publication routine once. Existing replaceForeignNeeded and publishPathOrNeeded are reused; publication's cache/relocation checks remain. Set-path removal precedence is visible at407 and431. This source review traces actual dispatch and composition, but does not replace the owner's separately pinned raw-operand/ordering/native tests with a semantic proof.

ClassPlacement factors unique dynamic-coordinate selection and direct runtime role discovery, extends the existing insertion function with last-SONAME replacement, and performs actual readback. MappedVersym and VersionDefinitions reuse that same coordinate helper. CLI.lastDynString uses Array.findRev? instead of materializing and reversing a List. No measured performance improvement or whole-port concision follows. The compressed exact diff is supplied.

## Whole source cost

Counts use actual read_text().splitlines(), including proof text; external SDK/Cli and C support are separate.

| Scope |136 files/physical/nonblank|cce files/physical/nonblank|
|---|---:|---:|
| All tracked Lean incl tests/config/auxiliary |102 /30898 /27836|103 /31101 /28025|
| Patchelf source tree |98 /30834 /27778|99 /31037 /27967|
| Actual Main compiler import closure incl meta imports |85 /25132 /22505|86 /25335 /22694|
| Current default-module set, projected onto each revision |97 /30743 /27700|98 /30946 /27889|

Whole and Main source costs both grow203physical/189nonblank versus136, and57/49 versus held756. Trusted136 had98 setup records because it separately included SpliceSimprocTest; it is not part of the cce default98 or actual Main86. The projected default row deliberately avoids pretending those distinct98-module sets coincide. All modified source cost is reached by Main. Source usefulness, complete ABI/loader adequacy, whole upstream parity and concision remain outside this receipt.

Machine records contain exact source/setup/trace and imported/output facet hashes. review.py.gz is the exact executed audit snapshot with explicit historical temporary paths; it is retained for audit transparency and is not advertised as a portable clean-extraction builder. build.log.gz and mandatory.json.gz preserve the actual owner build/deletion evidence. No compiler artifacts or binaries are distributed.
