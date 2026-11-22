# Ordinary caller on Lean 4.36.0-rc2

The current-preferred core solver elaborates. Seven independent modules in the existing ELF editor fail on the newer SDK even with warnings permitted. The ordinary Main and enrolled Run consequently produce no executable. The measured editor reduction remains zero. [Full compiler diagnostics, source hashes and import graph](result.json.gz) · [Verified solver and complete candidate equivalence](../README.md)

The build authenticates all 148 original Main sources against the 4.29.1 manifest for Patchelf `15113183d0e1407909d782276815249138fb1c73` and Cli `7802da01beb530bf051ab657443f9cd9bc3e1a29`. It then applies the actual 4ccd flag-handler delta and the 84a7026b3 modern caller substitution. The patched Flags, Main and Run text hashes match the prior reached build. Those three sources are unchanged by the solver migration. The Main roster is 148 sources / 35,130 physical lines. The Run roster is 152 / 35,195. All 153 union sources total 35,264 physical lines. Each compile uses the same fresh flat interface directory, three independent jobs at most, and SDK `b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`. No prior project or Mathlib interfaces are supplied.

| Reachable failure on an original editor source | First diagnostic after permitting warnings |
|---|---|
| ByteLevel, line 64 | Bit-vector simplifier reports unknown identifier `int_toBitVec` |
| Decode, line 44 | Simplifier makes no progress and reports an ill-typed argument under implicit transparency |
| DynamicSection, line 183 | Size preservation of an array of widened indices remains a goal |
| SourceInsertion.RelocationRoles, line 39 | Simplifier makes no progress |
| SourceInsertion.RowDecoder, line 43 | Rewriting the `forIn` decoder loop no longer matches after elaboration |
| SourceInsertion.WorldGeometry, line 55 | Simplification of the role hypothesis gives a different expression from the required layered geometry |
| StoredNeeded, line 230 | A byte equality no longer solves the optional-byte `getD` goal |

A strict failure gets one retry allowing warnings so deprecations do not hide independent hard failures. Of 153 sources, 27 pass strictly, eight further modules elaborate with warnings and seven fail; 111 require at least one unavailable ancestor. Basic already fails strictly at line 85 on the deprecated `dif_pos`. Both Cli imports and the two new core-search leaves compile strictly. The partial build's regular artifact files total 23,648,096 bytes. The untouched frozen 4.29.1 successes and the modern leaf's full candidate digests are recorded separately. No 4.36 editor wrote a file, and the remaining modules' migration costs are unknown.

Run `python3 build.py /path/to/lean-4.36.0-rc2/bin /tmp/caller-results.json` from this checkout. A local lean4-cli Git checkout may be supplied with `--cli PATH`. Otherwise the two pinned Cli texts are fetched and authenticated. The script removes source and interface scratch at exit. [Build](build.py)
