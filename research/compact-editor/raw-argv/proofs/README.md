# File-action proofs at the POSIX argument entry

On ordinary product `ceb7cec46` and proof commit `425e48f99`, all 19 registered theorem types have the same 708,088 bytes as on `1f43e6e48`. Their SHA-256 is `ec2cec72caa9421b44b242f5164c9d2af6fb40ecb17ddd9b9fe62f305d4dd1e4`. Both NODEFLIB theorems retain both settings of the old-section modifier. The direct audit separately checks the type and axioms of `mainBytes_text`. Reproduce with Lean 4.36.0-rc2 by running `editor/proofs/check`. [Direct audit](../../../../editor/proofs/Audit.lean) · [NODEFLIB](../../../../editor/proofs/FlagFile.lean)

The equation states `mainBytes (args.map String.toUTF8) = main args` for every list of Lean strings. This equality of the new entry points includes the IO world after success and failure. The native launcher passes the bytes up to the first NUL in each operating-system argument to the byte entry. The proof starts at the Lean entry. Native tests cover the C++ handoff. The text-file hypotheses still apply, including a plain final filename, a literal operand outside response syntax where required, and each editor's original-file and file-effect assumptions. A free filename starting with `@` is still a filename. A UTF-8 `@file` in an expanding argument role can supply arbitrary bytes. An invalid-UTF-8 output filename supplied this way now reaches a writer. This refutes universal behavioral equality with the former executable even when every OS argument is valid UTF-8. [POSIX adapter](../../../../editor/Editor/output.cpp) · [Parser, run loop and embedding](../../../../editor/Main.lean) · [Running packages](../README.md)

The proof instantiates the parser with text words, proves its read reinjects exactly the old IO action through `EIO.adapt Sum.inl`, and transports bind, maps, base actions and the handler. This preserves environment lookup, the conditional pre-read debug line, the actual read, the ELF edit, the conditional pre-write debug line, the write, and the stderr continuation at the failed action's world. The print-before theorem now quantifies over a command record whose inputs and output can carry raw words. The common hash authenticates type expressions, including references to that record and to `main`. The file-action equation establishes their text-file behavior. [Read and file action](../../../../editor/proofs/OneInput.lean) · [CLEAR](../../../../editor/proofs/ClearFile.lean) · [BUILD](../../../../editor/proofs/Published.lean) · [Changed OS ABI](../../../../editor/proofs/AbiFile.lean)

A test replaced only the byte-write field of a buffered `IO.FS.Stream`. The same valid UTF-8 diagnostic was captured under `putStrLn` and lost under `write`. Run `lean --run research/compact-editor/raw-argv/proofs/Stream.lean` from the repository root. The ordinary command keeps the text handler for ordinary IO errors and writes bytes for the raw diagnostic constructor. [Executable negative control](Stream.lean) · [Lean's stream interface](https://github.com/leanprover/lean4/blob/b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a/src/lean/Init/System/IO.lean#L695-L733)

| Maintained physical lines | 1f43e6e48 | ceb7cec46 with 425e48f99 |
|---|---:|---:|
| Ordinary Lean | 3,672 | 3,718 |
| Additional product proof modules | 665 | 665 |
| File proof clients | 451 | 516 |
| Lean subtotal | 4,788 | 4,899 |
| Direct audit, separately | 42 | 45 |
| Native adapter | 66 C | 123 C++ |
| Product Lake | 16 | 17 |

The file proofs cost 65 extra Lean lines. Rewriting by the byte-entry equation transports them all on encoded strings without duplicating any file theorem. The direct audit grew by three lines. The totals include the header change on the integrated product. [Product source and consumers](../README.md) · [Strict direct check](../../../../editor/proofs/check)
