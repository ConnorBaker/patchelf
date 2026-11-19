# Production removal and the runtime path equation

For this operation, the requested result is the old sequence of interpreted entries with every RPATH and RUNPATH removed in order. The formal public theorem derives this equation from source conditions on a stripped ELF64 AArch64 file carrying a single trailing path. Production supports additional row shapes. The two implementations also choose different bytes for the new first terminator. [Formal meaning and public theorem](../stripped-runtime/removal/sources/StrippedPathMeaning.lean) · [Formal source and admission](../stripped-runtime/removal/sources/StrippedRemovalSource.lean) · [Production flag branch](../../../../../../lean/Patchelf/CLI/Flags.lean)

On the cache-absent, sole-trailing-path profile, the production dispatch theorem now derives the table selection from the parsed file, proves that the section and program views agree under the stated source condition, and follows the flag through to its actual post-write step. The compactor result below supplies the intermediate byte and row equations. Proving that the post-write step, trailer restoration and final validation publish those observations remains open. [Dispatch theorem and source conditions](dispatch.md)

## Kernel result for the production computation

`compact_readback` calls the actual production `compactDynamicRows` with the removal predicate. Its source assumptions bind a section selected by production and its decoded rows, with an arbitrary-length prefix of nonnull nonpath entries, one path, and a terminator. The prefix entries must read from that section origin in the input. The changed slot must fit, and the supplied decoding capacity must reach it. These hypotheses imply three facts together about the **actual produced byte array**:

* It has the source length.
* Running production `Decode.decodeDynamic` on it at that origin yields the complete source prefix followed by `DT_NULL(0)`.
* Every in-bounds production byte read outside the path’s former 16-byte slot has its original value.

The proof follows the compiled range loop, production splice, and production recursive table decoder. An in-bounds premise matters because an oversized splice can return the input. The frame includes disjoint string pools and header bytes at their source coordinates. It gives a sufficient condition for their byte preservation. It does not bind the output program and section selectors, reparse the public CLI state, interpret text references from both outputs, or connect the two versions of Lean in a single kernel theorem. The actual `flagStep` and persistent-cache processing can change the byte array separately. The theorem covers the production compactor selected by that branch. The formal public theorem already derives output runtime interpretation from its own ELF header. [Proof and full hypotheses](Compact.lean) · [Compaction](../../../../../../lean/Patchelf/CLI/Maps.lean) · [Actual table decoder](../../../../../../lean/Patchelf/Elf/Schemas.lean) · [Outer public stages](../../../../../../lean/Patchelf/CLI/Flags.lean) · [Formal useful-source result](../stripped-runtime/removal/sources/StrippedRemovalEffect.lean)

## Native counterexamples and agreement

The replay compares the real production flag, upstream C++ at 2b4b49d, and the runnable formal constructor. It reads PT_DYNAMIC and resolves DT_STRTAB through a unique file-backed LOAD. On the ordinary fixtures it also checks the SHT_DYNAMIC origin and linked string-section coordinates. It compares every active tag/value, pool bytes and the strings referenced by tags 1, 14, 15 and 29. The native executable calls one of two private providers under the same LD_LIBRARY_PATH. [Fixture and resolver experiment](../stripped-runtime/provider-choice/README.md) · [Five exact inputs, outputs, errors and changed bytes](observed.json) · [Executable replay](replay.py)

| Source | Production and upstream | Formal constructor |
| --- | --- | --- |
| One trailing RPATH | Same bytes from both. New NULL value 0. Provider changes from 11 to 22. | New NULL value 168. Same retained rows, string pool, and provider 22. |
| Duplicate RPATH | Both occurrences removed. Provider 22. | Shape refused. |
| Interior RPATH | Removed, with later entries compacted. Provider 22. | Shape refused. |
| Interior RPATH followed by numeric tag 0x70000035 | The moved value changes from 0x1234 to 0x1244. The slot address plus value stays fixed. Provider 22. | Shape refused. |
| Redirected SHT_DYNAMIC with no path, original PT_DYNAMIC with RPATH | Both succeed without changing any byte. Provider stays 11. | Source rejected for incompatible DYNAMIC starts or terminated capacities. |

The last control is an intentionally inconsistent source that still executes under the tested Linux loader. It demonstrates why a bridge needs an independently established agreement between the section-selected table and runtime table. The numeric-tag control exercises upstream’s actual slot-relative adjustment on an AArch64 input. It refutes raw scalar filtering across arbitrary production inputs, without establishing native MIPS semantics. Upstream and production leave the original inactive path text in the pool. [Pinned upstream compact and remove](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1781-L1805) · [Production section selectors](../../../../../../lean/Patchelf/Elf/ElfFile.lean) · [Recorded differences](observed.json)

A full refinement still needs a source-derived link from actual production parsing and cache processing to the table hypotheses, followed by transport of the header-selected runtime reads and strings through the outer CLI step. The formal admission protects eight tag bytes. Production zeroes sixteen bytes. A source proof must account for elected readers of the value word too, either by disjoint support or by proving their observed value unchanged. Exact file equality already fails on the unmodified provider fixture. For wider row shapes, position-relative fields need a specified referent or an explicit profile restriction.

## Reproduce

Build the production project at ce64dc3 with its pinned 4.29.1 SDK. The kernel check uses its imports, compiles this research module from source under the default 200,000 heartbeats, treats warnings as errors, and prints axioms for all nine declarations. The formal CLI uses the separately pinned 4.36.0-rc2 project. [Recorded compiler, hashes and axiom output](kernel.txt) · [Formal build and input instructions](../stripped-runtime/removal/README.md)

```sh
./verify.sh "$SDK_429" "$BUILT_PRODUCTION_LEAN_PROJECT"
python3 replay.py --fixture "$PROVIDER_FIXTURE" --production "$PRODUCTION_PATCHELF" \
  --upstream "$UPSTREAM_PATCHELF" --formal "$FORMAL_BUILD/remove-rpath"
```

The runtime replay requires native AArch64 Linux and the provider fixture's two shared libraries. The 171-line proof module is additional research code. Production source and behavior are unchanged.
