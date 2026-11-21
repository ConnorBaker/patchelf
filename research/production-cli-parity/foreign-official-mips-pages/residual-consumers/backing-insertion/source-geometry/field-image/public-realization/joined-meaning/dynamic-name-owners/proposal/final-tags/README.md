# What the final f400 checks establish

Apply the actual f400 SET with force=false and the 25 bytes `/nonexistent:$ORIGIN/libs` to free.elf. Probe.lean verifies the selected file byte for byte, then varies just the numeric tag of a single active row in that output. All three files preserve the requested four-tag linked and direct readings, mapped references and debugger values, initialized objects, versions and relocations according to the production checks. The nine-tag reader re-elects the named table and every runtime origin on each file.

| Changed tag | File offset | Unchanged index | Nine-tag result |
| --- | ---: | ---: | --- |
| Original MIPS_RLD_VERSION | 684 | 1 | Authentic selection |
| MIPS_RLD_VERSION → DT_AUDIT | 684 | 1 | Successfully decodes an extra reference |
| DT_INIT → DT_AUDIT | 564 | 4195684 | Rejects the missing spelling |

The second and third rows are deliberate output interventions. They disprove an implication from the listed terminal checks to nine-tag agreement. Only the first row was produced by the writer. No product or guest executable was built. A universal writer result would need to show absence of the five additional active tags after final section and runtime re-election on **every** admitted original. Equality of active rows and contiguous pool origins checked on the original does not itself supply that result. For a source containing only the four supported tags, each extra tag on output either adds an ordered occurrence or causes lookup failure. The existing four-to-nine proof applies when the active tag classifications agree and the four-tag read succeeds.

Use the f400 Lean 4.29.1 library as LEAN_PATH and run `lean -DwarningAsError=true --run Probe.lean free.elf free.elf.outfalse`. Use the original with SHA-256 `763ef130b7408293dd96622479b4fac534c540668dc34c59627f027b0de9b2ea` and selected output `6983308b2c2d74f6a9396c46be0fb6c0948099c192b31e9d07616a17420975fc`; the probe checks output equality and asserts both intervention outcomes. The numerical columns printed in result.txt are row ordinal, physical tag offset, and old value, followed by three booleans for all existing checks, successful nine-tag reading and equality with the authentic reading.
