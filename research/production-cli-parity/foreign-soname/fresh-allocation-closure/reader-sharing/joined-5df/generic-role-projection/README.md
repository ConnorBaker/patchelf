# One selected dynamic role across SONAME and raw NEEDED

A dynamic role supplies the file-backed table, its ordered rows and its selected string pool. The action qualifier already computed all three to interpret a name edit. Returning that value along with the existing proof lets the GNU version reader use the actual selected table and pool again. This matters when the section and runtime roots differ. The GNU reader still elects DT_VERDEF and DT_VERDEFNUM independently, then reads the nominated table and its names. The section-rooted reader still checks its own linked section, sh_info and pool. The source qualifier uses the input and its licensed prospective assignments. None of these source decisions requires first running the setter. [Generic role](changed/SonameProjection.lean) · [runtime versions](changed/RuntimeVerdef.lean) · [linked versions](changed/LinkedVerdef.lean)

The real add/remove NEEDED callers retain the former `ActionReadback` type, constructor and fields. The old `qualifyDirect`, `qualifyAction` and `qualifyRoles` signatures are preserved. An all-input theorem compares the complete successful witness or error against the old reader for any supplied action and any count function. Count identity handles setting an existing SONAME, increment handles prepending NEEDED, and the removal caller uses its own computed decrement. The richer role is internal to this choice. Source clients of the stored SONAME research `Prepared.refs` field need `.toActionReadback` to obtain the former type; its structure constructor changed. Two actual callers required that edit. [Generic equivalence](comparison/ActionComparison.lean) · [two migrated callers](changed/StoredSonameCommand.lean) · [stored preparation](changed/StoredSonameSource.lean)

The library-size result depends on sharing three *existing mathematical statements*. The stored and allocation branches both obtained file backing from the program fields and file size; they both computed DYNAMIC extents by filtering those fields. The nominal program-field equation used during i386 selector retention was also duplicated in the ordinary stored writer proof. Each statement now has one proof. These changes leave the production readers, writers and ordinary executable unchanged. [Backing from source fields](changed/ProgramBacking.lean) · [DYNAMIC extents](changed/AllocationBacking.lean) · [nominal fields](changed/MappedElection.lean) · [stored relocation use](changed/SonameRelocations.lean)

### How the costs changed

The richer record and compatibility adapters alone increased the six-root research union by one physical line. Removing the repeated field/geometry proofs brought the joint change to a reduction of 15 physical and 21 nonblank lines. Every affected individual caller imports more source. The union already contained the allocation backing and extent proofs. Their new consumers now pay for these shared files when counted in isolation; the union counts each file once. The joint saving is 0.33% of the old six-root research union; the ordinary binary has zero source retirement. The dependency-pair count in the six-root union went from 3,067 to 3,096. [Prior and candidate compiler inventories](baseline-bindings.json.gz) · [candidate census](bindings.json.gz)

| Complete research root or union | Prior physical lines | Candidate physical lines | Change |
| --- | ---: | ---: | ---: |
| Fresh SONAME command | 3,721 | 3,726 | +5 |
| Stored SONAME command | 1,542 | 1,565 | +23 |
| Matching SONAME identity | 16 | 16 | 0 |
| Common stored RUNPATH | 137 | 137 | 0 |
| Stored raw NEEDED addition | 660 | 689 | +29 |
| Raw NEEDED removal | 732 | 761 | +29 |
| Six-root union | 4,599 | 4,584 | −15 |
| Actual raw NEEDED main | 1,204 | 1,233 | +29 |
| Six roots and actual raw NEEDED main | 5,071 | 5,056 | −15 |

The six-root union adds one module, from 65 to 66. With the public NEEDED main, it has 73 research modules, 90 production modules (26,284 physical lines) and two external Cli modules (1,778). The 5df production hash, ordinary program and matched caller are held fixed. The seven raw NEEDED public source leaves and their native driver match the published 5df evidence at `2a7ece19162f9646c24c39f609f622fb51083c9c`. Measured execution speed and compactness of individual executables remain separate questions. For a shared proof library the new role eliminates duplicate semantic work. For a narrowly imported single caller the earlier source has the smaller measured footprint. [Verification](receipt.json) · [complete reverse dependency list](reverse.json)

### Contract and controls

- For all source files and requested strings, the stored SONAME comparison proves the same acceptance and first diagnostic at all three preparation endpoints. Both ordinary commands still establish their previously declared output observations on every admitted input. The fresh allocation profile retains its common-owner restriction. The stored writer admits differing section and runtime meanings. [Stored all-input theorems](comparison/soname/AllDomains.lean) · [public family descriptions](../README.md)
- For all source bytes and raw requests, the old and new *actual raw NEEDED* add and remove qualifiers return equal `Except` results, including successful source certificates. The result lifts to both ordinary main source qualifiers; add uses the original shared action with increment and removal uses the actual shape-dependent decrement. The baseline expression is reconstructed from the original source and the complete previous `ActionReadback` value. [Ordinary and core source equivalence](comparison/NormalDomain.lean) · [extraction and check](comparison/replay.py)
- The executable controls cover 20 ordinary SONAME edits with emitted-file readback, four identity inputs, two path cases, 16 raw NEEDED core qualifiers, 16 ordinary NEEDED source qualifiers and 24 ordinary NEEDED executions with raw and response-file arguments on ARMhf and s390x. The compiler checked 2,125 declarations in the 73-module research closure. The additional 10 comparison-only Lean files contain 587 physical lines. These migration witnesses do not enter the command or any of the six measured root cones. [Command receipt](needed-native.json.gz) · [axiom audit](audit.txt)

Run the executable reconstruction against the verified parent proof output. The optional control inputs and how to generate the two libz datasets are described in the parent. The all-input check uses separate reconstructed source directories so it can check the baseline text before building the comparisons.

```sh
python3 replay.py --sdk "$LEAN_SDK" --production "$PRODUCTION" --parent "$BASELINE/proof" --out "$CANDIDATE"
python3 comparison/replay.py --sdk "$LEAN_SDK" --production "$PRODUCTION" \
  --baseline "$BASELINE/proof" --candidate "$CANDIDATE/proof" --out "$COMPARISONS"
```
