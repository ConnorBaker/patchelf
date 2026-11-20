# Independent review of the shared validator

The public source qualifier and its exact errors are preserved for all inputs to `FittingCommand.directRun`, including explicit obsolete/live query lists. The final sources are at 75e6dc06. The ordinary marked Nix executable qualified independently and its actual 8,288,104 emitted bytes matched the native file. The byte at offset 852 remained 165. This comparison used the default RUNPATH request and an empty query list. The primary review covers nonempty queries and the earlier source restriction.

| Lean roots | Primary 2b6f0e40 | First af292a5e | Final 75e6dc06 |
|---|---:|---:|---:|
| Actual literal command, modules / physical lines | 225 / 43,229 | 220 / 42,834 | 218 / 42,830 |
| Diagnostic and both retained clients, modules / physical lines | 229 / 43,361 | 231 / 43,371 | 229 / 43,359 |
| Same retained union, nonblank lines / bytes | 39,220 / 2,156,551 | 39,231 / 2,156,883 | 39,217 / 2,156,785 |

The final literal cone removes 399 physical lines. Keeping both `ValidSlot` and `ParseSlot` saves two physical lines and three nonblank lines across all live consumers. That union adds 234 source bytes. These totals include all production and external Cli imports. The comparison proof is an additional audit root. Counting it with the retained clients gives 230 modules, 498 direct and 8,485 transitive project bindings independently checked. Ten selected final modules and nine first-trial modules were strictly recompiled to matching artifacts and rechecked by the kernel.

## Comparing the actual predecessor

Run `python3 verify.py` in this directory. It retrieves the original definitions from Git at 2b6f0e40, checks every renamed body against the comparison source, verifies the compiler import hashes, and traverses the three captured graphs for both root selections. The unchanged final comparison source also compiled under the original imports. The theorem `same_run` in both environments uses only propext, Classical.choice and Quot.sound. The results cover the whole dependent returned object or the exact error at this named command.

Instance selection changes in the real command. The original elaborated `direct` used the research DynTag decision and the successor uses the ELF decision. Original source validation used the Enroll StringTable decision. The successor uses the TypedFrame decision. `Decisions.lean` checks the forwarding StringTable instance by reflexivity and proves equality of the two decisions pointwise using subsingleton elimination. `PriorInstances.lean` separately checks the original registered decisions under the original imports. The final named compatibility imports compile, including both historical top-level decision names. Generated private auxiliaries do change. The first trial lacked the original generated StringTable instance name even after importing its compatibility client.

Recursive declaration inspection of the historical command in the two actual comparison environments found two shared declarations with changed bodies in the affected modules. Both were theorem proofs, `Coordinates.validated` and `FittingSlot.covered`. The former now invokes the shared validation theorem and the latter uses a moved private proof. The complete executable shadow definitions and their direct references agreed under inspection. The two final comparison artifacts have different hashes across environments. The kernel proof, historical source comparison and explicit decision equalities carry the behavioral result. The probe hashes in `review.json` are diagnostics.
