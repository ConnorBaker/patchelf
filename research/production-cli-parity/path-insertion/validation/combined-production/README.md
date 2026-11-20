# Pathless RUNPATH insertion on the combined production writer

The existing source-qualified theorem and certified executable compile against production revision `f6bdbde`, which includes GNU version-definition checks during obsolete path cleanup and byte-preserving path shrinking. The theorem still requires the ordinary native zero-advance source profile and a nonempty RUNPATH request. It yields the actual emitted bytes, their validation, both ordered string observations, and the explicit-destination flag action at the single reached input read. The certified value also retains the elected foreign segments. [Public theorem](../typed/NativePublic.lean) · [Certified value](../../source-stage/CertifiedWitness.lean)

The accepted source already has no RPATH or RUNPATH, so the real class writer selects insertion before the slot-replacement VERDEF checks. The literal flag route converts the request to UTF-8 earlier in the combined implementation. Its existing publication proof still reduces. Three ancillary proofs in the imported historical modules initially failed. The patch follows the new raw byte delegation, proves both VERDEF-corroborated reuse and fallback produce the same source-selected pool reference on pathless reuse, and follows the shared raw string-list reader through its IO wrapper. It introduces no assumption about target validity or absence of VERDEF. [Transport patch](proof-transport.patch)

The proof build started with an empty research object directory on the verified combined production parent. The 56 modules came from the historical compiler-bound source catalogue, including the documented `OriginalFields` substitution for the ordered-write trial. The original evidence for production `3b5f6f9` remains separately reproducible. [Source and binding receipt](receipt.json) · [Historical import selection](../../comparison/public/README.md)

Production revision `040cd58` shares the default `growEOFWith` output proof across nine observers. From the verified combined parent, its source change affects 47 of the 56 research modules transitively. All 47 were recompiled. The nine other modules retained identical source throughout their import chains and were rebound against the successor. The two research proof adjustments remain identical on both production revisions. [Successor source-reverse selection and compiler bindings](proof-successor.json)

For the literal argument `$ORIGIN/lib`, the certified and public outputs matched on the pinned AArch64 `true` and `apt` files. On `true` with one occupied gap byte, source admission refused and preserved its destination. The literal command succeeded using another layout. These are finite controls for this operation. The transport makes no claim about replacement and shrink applicability or about public parity for arbitrary ELF inputs. [Controls](controls.json)

From the research checkout run the following with the matching SDK, AArch64 fixtures, either verified production checkout and its built CLI. The output directory must be fresh. The replay selects the historical source bytes, applies the two-file proof patch, checks all selected research source hashes, compiles the actual proof closure, and invokes both the certified computation and the literal command.

```sh
python3 research/production-cli-parity/path-insertion/validation/combined-production/replay.py \
  --research . --production /path/to/combined-patchelf \
  --sdk /path/to/lean-4.29.1-linux_aarch64 \
  --cli /path/to/combined-patchelf/lean/.lake/build/bin/patchelf \
  --output /path/to/fresh-proof-directory
```

For an existing verified research build, supplying `--verified-objects /path/to/research/olean` rechecks each selected source, compiler-reported dependency and object against the chosen receipt before running the same file controls.

## Raw process arguments and the public executable

Production `87ac76c` distinguishes typed option values from byte-valued paths. The migrated `native_public` proves the actual top-level `main` result for a literal `--set-rpath` request when Lean's argument contains no U+FFFD replacement character. The proof follows the process-aware parser, the request byte representation, the typed writer, the reached input read and the explicit output action. Error handling is retained. The leading hyphen selects the flag parser directly. Its proof uses Lean's string-prefix theorem with the literal suffix `-set-rpath`. The programmatic `runFlags ... false` result retains its previous request domain. The ELF source admission is unchanged. [Proof migration](argv-transport.patch) · [Literal prefix](LiteralDash.lean)

For insertion the writer now checks the C-string prefix of a counted path, including when a file-backed operand contains a NUL. The existing source qualification already proves the nonempty request contains no NUL. The proof derives absence of a terminator in the request and reuses its existing full-path readback. This source theorem leaves embedded-NUL input, positional file expansion and the general raw FFI outside its contract.

On the pinned `true`, raw path `7a ff` and valid UTF-8 `7a ef bf bd` both present as `z�` to Lean. The real executable stored their respective distinct byte strings. The valid UTF-8 request `zλ` is inside the direct-argument condition and was read back as `7a ce bb`. The original two certified successes and occupied-gap control also retained their outcomes. [Operand controls](literal-boundaries.json) · [Compiler bindings and axiom audit](argv-receipt.json)

The final closure has 57 modules and 5,937 physical lines, 26 more than the previous 5,911. From the `040cd58` research closure five modules retain unchanged transitive sources through the raw-argv changes, while affected modules are rebuilt. The final Main-only dispatch change has five research descendants. The final stage also rebuilt the retained-result module whose earlier binding record had not completed, and added the literal-prefix proof. All 1,881 owned declarations were re-audited. The historical receipts still select their original code, controls and command contracts.
