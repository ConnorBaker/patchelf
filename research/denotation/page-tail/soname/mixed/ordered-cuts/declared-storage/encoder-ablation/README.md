# Can the existing encoder account for DYNAMIC storage after DT_NULL?

Keep the d111 geometry check. Folding over the encoder gives the exact same test in three fewer shipping lines, but serializes the headers and every file-backed section a second time on the extended-storage path. The change does not simplify how the extra bytes are emitted.

The trial changes only the predicate passed to `need` inside `encodePathStorage`. It interprets each write of `Encoder.encodingWrites` as “the proposed suffix is disjoint from this write”. Thus section selection comes directly from the ordinary encoder. Actual serialized payload lengths equal `encodedSize` by `Section_writeContent_size_eq`. The fixed header sizes follow from their existing schema laws. The array fold accounts for NULL/NOBITS exclusions and zero-length extents. [All-input guard proof](Guard.lean)

The replay compiles the original bodies under fresh names and proves their definitional identity against both original declarations. It then recompiles only Flags on the trial and proves equality of the two complete functions, including `@placedStringPool` with its explicit optional path index. These equations preserve all returned bytes and exact refusal strings for arbitrary inputs. The normal flag entry also returned the same status, diagnostic and destination on all six registered files. Widths 39 and 40 keep the 160-byte section, 41 grows it to 176, the marked 96-byte object requires 224, 120 requires 240, and 121 refuses while preserving the sentinel. The replay verifies each original hash before and after. [Actual normal commands](controls.json)

The output for the marked 96-byte object demonstrates why storing additional live DYNAMIC entries would change the typed interpretation. Its descriptor spans fourteen 16-byte words. Ordinary `Decode.decodeDynamic` reopens ten entries through DT_NULL. Decoding all fourteen positional records and re-encoding them preserves the entire 224-byte wire image, including both 0xb7 marks. Installing those fourteen as the typed array makes `ElfFile.dynamicTerminated` false because DT_NULL is now early. That array could serve as a temporary serialization device if its byte and extent behavior were separately established. The existing validated DYNAMIC interpretation cannot consume it as its live rows. Also, `GrowEOF.rangeOverlapsSection` counts an empty regular section strictly inside the candidate interval as an overlap, whereas the selected guard and actual writes allow it. [Executable typed-array discriminator](Timing.lean)

| Cost on the same normal Main roster | Parent | d111 | Trial |
|---|---:|---:|---:|
| Project modules / direct edges | 146 / 343 | 146 / 343 | 146 / 343 |
| Physical source lines | 34,613 | 34,657 | 34,654 |
| Net lines over parent | 0 | 44 | 41 |

The line saving is four predicate lines replaced by one. The two universal laws add a 29-line guard module and a 95-line comparison module generated from the original source, including the two original function bodies. Counting the whole Main and those two verification modules gives 34,778 lines. The baseline definitional-binding check, timing/typed-input probe and Python replay are separate test artifacts.

In one Lean 4.29.1 VM run on the actual marked file, 50 disjoint queries took 0.84 ms using the geometry and 20.24 ms using the encoder. The stream covers 1,339 serialized bytes per evaluation. Replicating only its DYNAMIC rows 64 and 512 times brings the stream to 11,419 and 83,099 bytes and the measured times to 195 and 733 ms, respectively, versus below 1 ms for geometry in that run. Both methods returned true on all 50 queries in each regime. Replication tests cost only and does not assert that the artificial layouts are valid executables. These are isolated VM guard timings, not whole-command or AOT timings.

Reproduce with the flat source/interface prefix from the d111 normal build, its product Git repository and the pinned SDK bin directory. The runner uses a temporary directory.

```sh
python3 replay.py --sdk "$SDK/bin" --flat "$D111_FLAT" --repo "$PRODUCT_GIT"
```

Product source `d11194a45377c8ad22f607ec3401e7c16eb21619` has Flags SHA-256 `e519b1f69b465811838fa0d4c03b06a57198105596b92e63dac336c7d21280e6`. The trial Flags SHA-256 is `2b7642f7fd7fbf2dbb4cb51431271a4e1b2d26a4aba0cf4e298b8a424536ebeb`. No product ref or native executable was created. [Normal d111 binding](../normal-native-d11194a45/main.json.gz)
