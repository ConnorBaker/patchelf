# Fitted path writes and original version-name lookups

On `9e5495de`, `replacePathBytes` applies `rewritePathRange` to the original typed dynamic string pool once `exclusivePath?` selects a slot. For a fitting request, `rewrite_keeps_name_iff` proves that the actual lookup at an original index yields the same spelling exactly when `NameAgreement` holds. The index may designate a version-need provider, an auxiliary name, a suffix or the empty string.

The inputs are a successful original lookup, ordered slot bounds, an in-pool slot end, and a request that fits. The finite byte check uses the original pool, request and slot positions. It includes the original terminator, the new terminator and any scrubbed bytes between it and the slot end. Disjoint supports automatically satisfy it. An overlapping write can satisfy it when the proposed bytes agree. The theorem covers each supplied pool and index. Re-election of version owners and transport from the typed pool into a particular emitted ELF are separate caller obligations.

The two imported proof files in the parent directory are reused unchanged. Run `./verify LEAN_SDK PRODUCT_LEAN_DIRECTORY` with the built production checkout. Verification compiles the two imports and this leaf, replays the three modules through the kernel, and evaluates five byte-level controls on the actual writer and reader.
