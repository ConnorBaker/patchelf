# A cache-invalidating path edit that preserves another mapped NOTE

On the equal-padding fixture, the original path A resolves libalias.so and returns 35. The requested path B resolves a different library returning 88. A separate mapped NOTE borrows just one zero padding byte from the cache. Its four-byte vendor descriptor reads ABCD. The pure remover preserves that descriptor. Applying the ordinary class-indexed path writer to the actual cache-free ELF also preserves it. The combined public command at 1474d69 and f1bd59d computes those same bytes and reaches B. The preceding 4e7f6dd command protected the note by refusing the update. [Original refusal](4e7f6dd.json), [1474d69](1474d69.json), [f1bd59d](f1bd59d.json), [actual intermediate computation](RemoveOnly.lean).

| Request on the cached source | Direct public observation on both successors |
| --- | --- |
| Set B using the flag or the legacy subcommand | The ELF equals the independently removed file followed by the public flag operation. The proposed native loader calls B/libalias.so and returns 88. |
| Set B and replace libalias.so with libmark.so | Same bytes as removal, public set, then public replacement in separate processes. The resulting two libmark.so dependency occurrences resolve in B and return 91. Upstream also reaches 91 and retains ABCD. |
| Set a raw directory containing FF via argv or a response file | The string in the emitted ELF contains FF. The native loader opens the byte-named path, linked to B, and returns 88. The raw literal and response agree for this operand. |
| Set B with a binary trailer | The emitted file retains the complete trailer including NUL and FF exactly once, returns 88 and equals the independent sequential output. |

Each successful request returns exactly the same file bytes on reissue. Keeping A on the original cached source is likewise byte-identical. The alternate fixture whose non-cache vendor name-length word actually changes when the cache is scrubbed still refuses with the destination sentinel intact. The original nine dormant controls and six standalone controls underwent separate runs on 1474d69. [Complete six-way differential and upstream compound oracle](constructive.py), [dormant cases](dormant-1474d69.json), [standalone cases](standalone-1474d69.json).

Twenty-one further cases compare a direct operation with applying the same argument list to the separately cache-removed source. The results depend on the actual consumer. Flag remove-rpath preserves the note while the legacy encoder here refuses. Both add-rpath forms and both add-needed forms refuse where their cache-free outputs would lose the note. Shrink-to-empty preserves its descriptor and the proposed loader then fails to find libalias in ordinary search. A path edit followed by a fresh cache build or needed-name removal returns 88 and preserves the note. A later debug-tag or NODEFLIB change that would lose it refuses. On three tests two different PT_NOTE rows contain equal vendor records at distinct mapped addresses. Set B and the combined replacement retain both occurrences, and adding a debug tag refuses. This distinguishes per-operation composition from the one-command cache-free routing choice. [Route and multiplicity observer](routes.py), [1474d69 executions](routes-1474.json.gz), [f1bd59d executions](routes-f1bd.json.gz), [second vendor record construction](double.py).

The legacy NEEDED wrapper at 1474d69 skipped its post-finish request check for cache-edited results. f1bd59d includes those results in the same check as ordinary byte results. Both versions produced identical observations on the two recorded groups of tests. To challenge the gap we made an opaque program payload start at the final byte of .dynstr. Ending just before the selected version filename word admits both binaries and gives identical output. Extending the range by four bytes causes the existing section-ownership check to refuse both outputs before the final check. The evidence establishes a source-level control-flow correction. These trials did not produce a corrupted file that passed the earlier executable. [Mutation and expected boundary](legacy-recheck.py), [both binaries and diagnostics](legacy-recheck.json).

## Reproduction

Use the pinned AArch64 proposed loader and its matching libc, the two-store provider world and a recent Python 3. First run the parent virtual.py with the previously verified 4e7f6dd binary, --retained and --save-fixtures pointing at a fresh directory. That writes the equal-tail-active.so and body-active.so inputs. Create the extra equal-descriptor input with double.py. Run the Lean helper on the source and on the doubled source with the coherent production LEAN_PATH from the same tested revision. It performs only the public pure cache removal. The inputs and both intermediate files must be distinct. The two-store builder supplies STORE_A and STORE_B. The raw root must be a short absolute directory in the caller's private workspace; share it between the two executable runs to reproduce the same raw request bytes. [Fixture generator](../virtual.py), [provider sources and loader pins](../../../cache-provider-identity/README.md).

```sh
python3 double.py "$FIX/equal-tail-active.so" "$FIX/double.so"
"$LEAN" --run RemoveOnly.lean "$FIX/equal-tail-active.so" "$FIX/removed.so"
"$LEAN" --run RemoveOnly.lean "$FIX/double.so" "$FIX/double-removed.so"
python3 constructive.py --cli "$CLI" --oracle "$ORACLE" --input "$FIX/equal-tail-active.so" \
  --removed "$FIX/removed.so" --incompatible "$FIX/body-active.so" --app "$WORLD/app" \
  --loader "$LOADER" --libc-dir "$LIBC_DIR" --path "$STORE_B" --raw-root "$RAW_ROOT" --fixed
python3 routes.py --cli "$CLI" --oracle "$ORACLE" --input "$FIX/equal-tail-active.so" \
  --removed "$FIX/removed.so" --double "$FIX/double.so" --double-removed "$FIX/double-removed.so" \
  --app "$WORLD/app" --loader "$LOADER" --libc-dir "$LIBC_DIR" --path "$STORE_B" --oldpath "$STORE_A"
python3 legacy-recheck.py --old "$CLI1474" --new "$CLIF1BD" --fixture "$VERSIONED_HIDDEN"
```

The last command takes the hidden, versioned cached executable produced by the NEEDED source-role fixture. The independent reader checks the unique file-backed addresses of the generated inputs; general page-alias and arbitrary loader behavior lie outside the executable test. [Versioned source-role fixture](../../../after-runpath-frontier/needed-runtime-cache-role/README.md).
