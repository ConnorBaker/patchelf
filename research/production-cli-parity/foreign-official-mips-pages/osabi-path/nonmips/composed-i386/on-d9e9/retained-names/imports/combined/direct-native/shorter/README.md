# Normal native and library comparison for the shorter grouped i386 constructor

A clean default Lake build on product `f6645b382e4a20170597d276320fb18972cc3a0e` completed 301 jobs. Native patchelf is 160,857,848 bytes, 8,432 bytes smaller than 535516a2. Its SHA-256 is `12730f1fd0df0e965d4befd1df35d19cbb7f12cb1f4d50d351351ed59b00d316`. The content-addressed executable was compressed to `~/.cache/patchelf-research/verified-native/<sha>/patchelf.zst`, decompressed and rehashed. The [prior comparison](../README.md) pins the 535 and fe6e executables.

| Default-target closure | 535 modules / physical / nonblank | f664 modules / physical / nonblank |
|---|---:|---:|
| Patchelf.Main | 153 / 34,912 / 31,361 | 141 / 33,814 / 30,345 |
| Patchelf umbrella | 59 / 22,326 / 20,013 | 59 / 22,326 / 20,013 |
| Union | 165 / 40,166 / 36,194 | 153 / 39,068 / 35,178 |

The 1,098-line reduction reaches the normal executable and the union. The clean compiler ledger binds 256 original project paths, 153 compiler setups, 8,923 dependency artifact references, 454 distinct imported artifacts, the roots of all 153 compiled modules and 142 native link inputs. [Bindings](bindings.json.gz) · [Exact closure census](census.json) · [Build log](lake.log)

The existing umbrella ELF client, CLI constructor client and [source-qualified public client](DirectApiCheck.lean) passed unchanged. The latter instantiates construct_of_prepare and imports both runFlags and classOsAbiPath. The bare umbrella continues to omit the direct constructor. **A lower-level source API did change.** The [same client](OldProofClient.lean) importing Flags type-checked Stage.realizesModel on the 535 module port and reported an unknown constant on f664. That theorem related the old allocator schedule to the emitted bytes. Clients requiring this stronger equation need its historical proof or a separately charged replacement. [Old type](old-proof-positive.log) · [New result](old-proof.log)

The native runs compared exit code, diagnostics, stdout, mode and destination bytes on the same ten literal requests as 535. Both path modes matched on ordinary grouped SET, keep-old-sections, empty path, explicit 8192 refusal and standalone SET. Each failing case retained the sentinel at mode 0640. [Native comparison](focused.json)

All 155 individual regression verdicts matched both 535 and fe6e. The upstream scripts gave 65 passes and nine skips, the local project gave 80 passes and one skip, and the upstream seeded property trial gave 25 passes and six skips. The 63 fixture digests, all individual scripts, tools, generated hello, skip logs and invalid-ELF diagnostics matched the historical receipt. The suites and native outputs are finite observations. [Per-case comparison](suite.json.gz)

For replay use an empty STAGE, create STAGE/prior from the existing 8bc57679 direct-native directory, and run this packet’s build.sh and bind.py with the arguments from the prior README. Run the prior fixtures.sh followed by this packet’s run.py. Use the prior focused.py with the decompressed 535 binary. The compatibility probes are ordinary external Lean clients, checked using the SDK's lake env lean with warnings as errors. OldProofClient must be checked independently against each revision.
