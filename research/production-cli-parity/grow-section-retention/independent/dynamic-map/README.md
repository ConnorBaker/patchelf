# Independent shared dynamic-map review

The frozen f639798 successor of 287bdfe changes Encoder and GrowEOF by −324 physical lines. Fresh extraction from each compiled environment finds all 319 retained public theorem types and 53 public definition bodies equal. All 420 newly owned declarations use only standard axioms. The executable bytes remain equal; generated C is not claimed equal.

The new map theorem requires source validity, actual selected pool/table/index agreement, a bounded selected index, unchanged tags and unchanged values of string-reference tags. `MapScope.lean` independently checks why tag and string-index conditions matter. It also shows that typed `IsValid` allows an arbitrary STRSZ numeric value; loadability and full runtime interpretation are separate obligations. These are typed-IR countermodels, not native ELF fixtures.

All 96 selected source/build inputs match Git. Recomputing the original compilation source bindings yields 1,461 matches and no mismatches, with 25 Lake-recorded source-reverse modules. Two auxiliary owner checks are counted separately. Public consumers are checked against the final source-rebuilt proof parent, rather than reusing stale ancestors from the first reduction.

Run `MapScope.lean` with the selected project's library on LEAN_PATH and the pinned Lean 4.29.1 compiler, warningAsError=true and maxHeartbeats=200000. `Exports.lean` reproduces the compiler export inventory in each selected environment. The structured receipts record exact counts and source hashes.

Three selected downstream consumers (`NativePublic`, `CertifiedWitness`, `UsefulCleanup`) were independently compiled with warning-as-error and the default 200,000 heartbeat limit, using the final source-rebuilt ByteAdmission/GNU parent. This is three fresh leaves, not another full cold proof graph. Initial root-directory invocation failed before compilation; corrected source-directory invocations all passed.
