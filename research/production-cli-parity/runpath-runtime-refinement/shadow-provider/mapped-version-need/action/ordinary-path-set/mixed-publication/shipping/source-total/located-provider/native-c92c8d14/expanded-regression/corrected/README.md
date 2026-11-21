# Corrected final regression and complete local discovery

Final test-only source **6ed8613330bad0111c6a3b8845c0d8b9f8cfb2fd** directly extends the exact c92 product. It supersedes ebac's observer oracle. Only the fixture reader and explanation differ: imported symbol binding masks the VERSYM high bit, request.hidden comes from the version auxiliary, requirement flags remain observable, and nonimported bindings retain exact raw selection. Four observer controls distinguish ordinary-high-bit equality, changed auxiliary high bit, flags-only requirement change and exact-binding high bit.

The final case separately passed on the same already-built native `c08a20f024939600f0176b6515faeb9d8196accbcf79f8bd39c83c9d47082d5c`. **The entire corrected 82-case local harness was rerun**, exiting zero with **81 passed, zero failed, one skipped**. All 81 historical local verdicts remain unchanged. All **204 tracked test files and executable bits** match this exact corrected Git tree; the only extra files are generated scratch outputs. This checks real checkout/discovery and interactions, not just a standalone test.

The **156 named-result scope** is explicit: 74 official cases actually run earlier in this same c92 native campaign (65/0/9), plus these 82 freshly rerun corrected local cases (81/0/1). No official case is claimed to have been rerun after this test-only correction. The original `suite.json.gz` remains unchanged, and properties remain the recorded 25/0/6, seed 20261119. The executable was not rebuilt.

`test-tree.json`, `inputs.json`, `local.log`, `standalone.log` and `results.json` bind this final execution. `independent-author.json` separately attributes the author's corrected clean-extraction replay: 87a expected refusal, eff95/c92 pass. The earlier full local run under ebac is retained only as a predecessor oracle record.

After a fresh parent baseline replay, run `python3 expanded-regression/corrected/replay.py REPO STAGE`. It adds the final four test files, verifies the complete tracked test tree and executable bits, then runs the case and full local harness using the existing exact c92 binary. Skip the superseded initial extension when following this route.
