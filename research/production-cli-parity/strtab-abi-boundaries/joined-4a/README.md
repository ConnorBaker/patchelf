# Joined 4a467 replay

The integrated `4a467e7f` build includes the ABI patch and compiled downstream adapter. This independent review uses its existing immutable executable and libraries; it performs no second build.

Seven actual parser/validator controls pass: empty tables with zero symbol names are accepted; nonzero empty text remains legal; a nonzero out-of-range name is rejected; first/last NUL violations and a bad initial shstrtab byte are rejected. Installed true, apt and bluetooth-sendto parse and validate. Actual native `--set-rpath /example` on true and apt succeeds, preserves each input, and produces the exact prior 744d output hashes. Both emitted files parse and validate under the integrated ABI predicates.

The original packet's pending whole-build qualification applies to its original isolated cut; this supplement binds the later integrated build. Compiler-wide provenance belongs to the integration owner's bindings receipt. These finite controls establish neither all ELF validity nor general source-useful transformation success.
