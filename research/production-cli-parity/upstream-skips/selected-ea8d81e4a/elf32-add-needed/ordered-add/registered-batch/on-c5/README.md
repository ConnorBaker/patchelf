# Source-qualified ELF32 dependency additions on c5b5a914

The existing single- and two-operand source qualifiers and a new repeated-call qualifier reach the ordinary ELF32 ADD handler on product `c5b5a9143c1ee13596fdb48b09936602520f6df8`. Each returns bytes and a proof that, after the input read, the handler executes its actual output action with those bytes. File creation, permission changes and underlying operating-system writes can still fail. Native executions separately checked the files and guest lookups.

## What the source proves

`AcceptedAdd.fromOriginal` and `fromPair` keep their published types and source definitions. The one-call observations include fresh linked and mapped ordered string readings, elected source-address dependency readings when registered, and the existing i386 import and object readings. The normal registration theorem also covers successful earlier placement winners. These qualifiers cover the 4 KiB i386 no-runtime-cache profile with the earlier insertion blocked. Their returned equations refer to the ordinary operation with the actual request. [Historical source and statements](../README.md).

`Reissue.publish` adds an independent caller. It elects a unique original GNU_RELRO base, measures the original active DYNAMIC prefix through its first terminator, and requires the projected target rows and pool to decode the requested prefix at that exact address within the original bound. The proof connects those projections to an actual fresh target read. ELF does not require application code to use this particular address. The genuine compiled client and its stripped copy provide a concrete user of the address. Each invocation here elects its range from that invocation’s original file. The finite chain checks additionally read all eight results at the unchanged initial client address.

Both callers use the same original-source prediction of the ordinary winner. The optional proof observation runs on its selected plan. The single-call wrapper supplies a trivially true observation. A failed extra observation can decline the repeat source certificate without gaining admission through a different placement. No extra fixed-address demand is imposed on the historical singleton or batch interface. [Shared proof](Winner.lean) and [repeated ordinary endpoint](ReissuePublic.lean).

## Bound inputs and costs

The normal sources at `ec1ac273d796b00eec09a398b961ad40e6a02b90` and c5b5a914 are identical. The latter carries the updated repository regression. Relative to the prior selected product, the only normal source edit is OrderedAdd, with 56 lines inserted and 13 deleted. The common prefix was produced by rebuilding the 27-module union of both predecessor source reverses, then checking every source, artifact and actual direct import. The two Cli modules come from pinned upstream Cli commit 7802da01. The SDK is Lean 4.29.1. [Normal identities](identities.json), [recompiled modules](reverse.json), [normal roster](main.gz) and [complete proof roster](bindings.json.gz).

| Imported root | Modules | Physical lines | Nonblank | Direct edges |
| --- | ---: | ---: | ---: | ---: |
| Patchelf.Main | 145 | 33,887 | 30,360 | 341 |
| UsefulAdd | 167 | 35,311 | 31,690 | 375 |
| ReissuePublic | 166 | 35,179 | 31,562 | 373 |
| Union | 170 | 35,450 | 31,818 | 379 |

The prior b192 normal-plus-batch union was 168 modules and 35,329 physical lines. The additional 121 lines in the current union include the product change, the optional observation in the shared proof, and the repeated-call endpoint. These are complete imported source counts. [Historical transfer](../on-b192/README.md) and [external proof source identities](proof-identities.json).

## Reproduction and controls

Run `python3 replay.py NORMAL_PREFIX SDK_BIN` in this checkout. The replay reconstructs all selected sources, compares each source, compiler artifact and direct imported artifact digest, checks four kernel roots, and runs the original controls in a temporary directory. It accepts a flat normal prefix containing the two pinned Cli sources and matching compiler artifacts. A `--proof PROOF_PREFIX` argument reuses any byte-identical external facets. Use `--bindings-only` for the graph and kernel checks alone. The portable binding replay rechecked all 170 modules. [Binding replay](portable.log) and [standard axiom audit](axioms.log).

Five genuine or derived inputs exercise 25 ordinary publications, including duplicate operands, existing names and reversed distinct operands. For 15 pair requests the original-source qualifier returns the actual output bytes and all three re-elected nine-tag string roles agree with the requested transformation. All 25 native and ordinary interpreted files retain the earlier byte digests. [Originals and previous published hashes](../on-b192/commands.json.gz) and [native single-call receipt](add-native.json.gz).

Three genuine package inputs received eight alternating additions each. The interpreted and native writers return identical files in all 24 cases. Each native target was read at both its selected header and its original fixed address. The source certificate was separately executed at calls 2, 3 and 8 on each chain. Its repeated reads use the original bounds of 160 bytes on the ordinary LLD input and 168 bytes on the two compiled-client variants. Twelve matched second calls on the previous native refused before changing their destination. The native owner also records 168 single-call and 288 repeated-call guest checks. [Inputs](source-cases.tar.gz), [original and emitted hashes](files.json.gz), [fresh ordinary readings](series.log), [source-qualified outputs](qualified.log) and [native repeated results](repeat-native.json.gz).

One additional unused dynamic tag is accepted. A conflicting readable-memory demand, two changed RELRO extents and three formerly unregistered layouts are refused with their destination sentinels intact. These finite results delimit the tested resident realization. [Control outcomes](controls.log).
