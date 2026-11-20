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
