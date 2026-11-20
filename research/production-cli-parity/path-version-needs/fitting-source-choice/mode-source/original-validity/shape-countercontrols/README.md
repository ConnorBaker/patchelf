# Source validity and section-linked version names

The forced mode qualifier accepts the original split-store DSO and the DSO with the order of two mapped hash tags exchanged. The physical RUNPATH tag changes from 29 to 15 and the contents of the selected 156-byte pool change. Original and resulting typed files both pass validation. Encoding the parsed result yields only 131,328 bytes of the 196,977-byte emitted file. Loading that encoding in a child process produces SIGBUS. The independent mapped-role reader reports that a mapping extends past the backing file.

The original tail-only qualifier also refuses the interior-stop control. Its generalized successor accepts, licensing 33 bytes at 2629 instead of the 87-byte tail. Separately changing just the final LOAD alignment from 65,536 to 16,777,216 makes the congruence check fail. The public command preserves its sentinel destination on this input. A section-shape law by itself does not discharge LOAD congruence.

## A distinct valid VERNEED pool

Editing only section 7's `sh_link` from 5 to 18 gives its provider the linked name `U_EH_FRAME_HDR` and two auxiliaries `DR` and `BAL_OFFSET_TABLE_`. The runtime roles still elect `libhiapi.so`, `VERS_1` and `VERS_2`. Each output preserves both sets. The frozen f8 ordinary command accepts using a fallback and leaves the obsolete store hash. Calling the existing lower fitting constructor on the same original removes that reference. Both edited DSOs return 35 and 99 from the two exported functions. Both actual mapped checks succeed. Changing the same field to 7 instead produces a VERNEED self-link. Both editing routes refuse it. The source still runs because these functions use the independently mapped runtime table.

`Alternative.lean` obtains the selected RUNPATH and its original spelling from the actual parser. It calls `MappedPathSet.versionSlotFrom` and `slot.val.convert 15`. This demonstrates a missed ordinary fitting opportunity on the f8 product. The section-shape proof changes no writer decision.

## Replay

Use Python 3 on AArch64 glibc. Supply the matching f8 executable, pinned Lean 4.29.1, a source-consistent ModePublication import directory and the genuine Nix scanner. The split-store source, separately ordered control, providers, baseline result and mapped-role reader are the inputs described by [the earlier consumer controls](../../consumer-controls/README.md) at commit `324950db`. Supply the interior-stop original from the source-validity domain. The driver refuses a different starting DSO digest. It creates the alignment and both link variants directly from this source. The destination directory must be new.

```sh
python3 replay.py --original "$SPLIT" --supplied-result "$FORCED" \
  --reordered "$PERMUTED" --interior "$INTERIOR" \
  --providers "$PROVIDERS" --alternate "$ALTERNATE" \
  --lean "$LEAN" --imports "$IMPORTS" --editor "$F8" \
  --scanner "$SCAN" --role-reader "$READ_ROLES" --out "$OUT"
```

`EmitCase.lean SOURCE OUTPUT` exercises the public qualifier's actual word assignments independently. It requires the same Lean import directory. The native scanner comparison above is specific to the frozen f8 binary.
