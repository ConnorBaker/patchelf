# Selecting a placement that preserves the imported version

The selected executable `87a36c086` and candidate `eff95d105` take the same ordinary request on a relocated i386 package: set RUNPATH to `$ORIGIN/a` and substitute `VER_2` for `libchoice.so`. Moving the source’s two version indices into a possible path window distinguishes obtaining a placement from preserving its meaning. On the original file both mapped roles read the version halfwords `[0, 2]`. On its first placement the path overwrites the imported symbol’s version. The selected normal command refuses and preserves its destination. A later placement leaves the version and requested provider readable.

The candidate first interprets the result of the existing search. If its elected objects and version bindings agree, the original publisher receives exactly those bytes. If that particular observation fails on an originally versioned role, the planner can try again. Every role supplies its own version-table address and the length read by its actual observer. The existing `mappedObjectReads` checks which original file bytes among the possible writes supply those addresses, byte by byte, through the original LOAD mapping. Its byte license permits a shared write with the same value. The normal elected meaning and final publication checks also apply to the retry. This uses sixteen additional physical lines in one production module. A successful existing choice can change a raw halfword while preserving the binding. [Seven controls for that distinction](../README.md) · [Original planner sufficiency and counterexample](../../README.md)

## Independent readback

Start with the `both-b` package from the [source fixture generator](../../../../production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/action/ordinary-path-set/mixed-publication/shipping/source-total/located-provider/fixtures.py). Write the little-endian UInt32 virtual address at file offset `0x6fd8` and the two original UInt16s `0, 2` at the indicated file offset. The alias original has SHA-256 `1ccf4764705ac8c0447343fd8afcee250d520ad65b242dc8d2568289396f3b73`. Both argument orders use the same request.

| Source | Version address / file offset | SHA-256 returned by the candidate mixed operation |
| --- | --- | --- |
| Original | Original coordinates | `75e7f7b64aa885331256e9206fa62b8f21dabd999bb9c5c048e871120db164bb` |
| Path would change version | `0x8020 / 0x5020` | `71dc3d9fa3a16cb8e5447bf3f639436e3f7b0246b73486b562fc1e5037b5b781` |
| Overlap with same byte | `0x8028 / 0x5028` | `fc131e20b65d64ad9bc09db67037136be8ccbdbdbd979024e15142dc3a09aef6` |
| Separate storage | `0x8060 / 0x5060` | `868f63bd0536f2c222f19ac87b6385bfbf67dbe4295ea8802485382beda03795` |

A separate Lean caller ran `mixedPathSpelling`, elected both tables from the returned bytes, compared startup objects, and applied `rolesMeaning` with the requested substitution. All four files passed. Each returned both byte vectors `[0,0,2,0]`. An earlier driver inspected the first plan even when a retry supplied the returned file. The selected native writes the original control and refuses the changed-version source with `distinct runtime DYNAMIC rows require another placement`. On the alias source, the relocated guest returns 35. With the candidate output it returns 88 with the new provider, 35 after swapping in the original provider, and 127 after withdrawal, for both lazy and eager binding. The current selection and ordinary public-proof status are in the [tracked plan](../../../../current-plan.json).
