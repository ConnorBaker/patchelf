# The ordinary path command’s framed-file override

When `CLI.framedPathFile?` returns a file and its input body passes the default byte validator, the returned file passes that validator. The theorem takes the successful result of the actual executable function. Its last guard supplies the equation between the validated body and the returned prefix. Lean’s `ByteArray.extract_append_extract` identifies the rest of that same file as an appended suffix, even if the requested extraction endpoint exceeds its size. The unconditional append theorem then applies. The selected bytes, path mode, section layout and trailer contents are otherwise unrestricted. [Actual option and its `getD` fallback](FramedGrowth.lean) · [Arbitrary append](../RestoreGrow.lean)

The restoration caller can take either the framed override or the independently validated restoration. `framed_getD` covers this choice including refusal of framing. The stored-winner proof invokes it at the actual `restorePathOutput` branch after obtaining body validity from the stored writer. The public FORCE theorem still has its own original source, hole and consumer conditions. [Stored/restored IO proof](../../../../restored-support/StoredRestore.lean) · [Source-qualified file action](../../../../restored-support/ChoiceValidity.patch)

## An execution that takes the override

The AArch64 DSO has nominal and page-selected DYNAMIC records at different file offsets, a marked byte at `0x26000` and two trailer bytes `13 37`. Both requests set `$ORIGIN/providers`. The stored-mode chooser declines. The ordinary writer produces the 196,977-byte body used in the test. The unframed restorer would append 65,568 extra bytes only when FORCE changes the mapped path tag. The real preferred writer and `flagFile` publish the same 196,979 bytes as the framing function on both tested revisions. [Exact original generation and execution](replay.py) · [Read, prepare, select and publish](ProbeFrame.lean)

| Request | Size before optional framing | Enters framing branch | Final two bytes | First 16 hex digits of published SHA-256 |
| --- | ---: | --- | --- | --- |
| SET | 196,979 | no | `13 37` | `ddefbac1f9a0cfe2` |
| FORCE + SET | 262,547 | yes | `13 37` | `7188833e7f885660` |

Each body and publication validates. Changing one byte of the supplied body keeps it valid but makes the actual framing call return `none`. The prefix equation is therefore observable in the executable selection. The tests run the production Lean command under the interpreter with actual file IO. [599 results](599-results.json) · [7a results](7a-results.json)

## Complete proof imports

| Revision | Existing Flags closure | With append and framed theorems | Direct import edges at framed root |
| --- | ---: | ---: | ---: |
| 599b3eb9f | 145 modules / 34,310 lines | 154 modules / 36,930 lines | 357 |
| 7a3a11569 | 145 modules / 34,313 lines | 155 modules / 36,941 lines | 359 |

The framed theorem module adds 48 physical lines and two imports over the union of its two direct dependencies. The 7a validation proof uses the existing successful-parse equation `validateBytes_of_parse`. The framed receiver, prefix theorem, NULL projections and observable outcomes are identical. Both variants were re-elaborated against the bound normal compiler facets and checked with `leanchecker`. A separate compiled Lean row-pattern trial removed eight proof lines by matching the filtered list directly. The integrated caller uses the frozen 48-line module. [7a change](7a.patch) · [Matched 599 bindings](599-bindings.json.gz) · [Matched 7a bindings](7a-bindings.json.gz) · [Row-pattern trial](row-pattern.patch)

Run the replay from this directory, once per verified product. The fixture comes from the pinned archived AArch64 DSO and its two providers. No product build is needed.

```sh
python3 replay.py --sdk "$SDK_BIN" --product "$PRODUCT_599" --variant 599
python3 replay.py --sdk "$SDK_BIN" --product "$PRODUCT_7A" --variant 7a
```
