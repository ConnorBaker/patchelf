# RUNPATH when the linked DYNAMIC table has room for only its original terminator

On the ordinary AArch64 APT package, the input's runtime DYNAMIC declares 592 bytes, while its linked DYNAMIC section declares 512 at the same file and virtual address. Row 31 contains the terminator and residual value 1540. The genuine runtime and section-linked string pool contains the requested name at 1540. A different section named `.dynstr` ends at 1540. Source SHA-256 is `0381b7429cb97428c64f8401a0757a10bee934d58574f7ccfe09cf57b8aaadb3`.

With `--set-rpath GLIBCXX_3.4.32`, prior B and 5bc produce an application selecting APT 9.7.6. Their output also contracts the runtime-declared string pool from 1703 to 1555 bytes. Ten of eleven GNU version auxiliary names now have a first NUL outside that extent. All eleven name encodings remain physically present. The 4a candidate refuses and preserves the existing destination.

A two-byte witness changes the low byte of the tag at offset 64976 from DT_NULL to DT_RUNPATH and the linked section size at offset 67336 from 512 to 528. The next original runtime row `(0,37)` becomes its linked stop. The actual section and runtime readers agree on the request and all 55 symbol names. All ordered GNU provider/auxiliary values, hashes, flags and indices remain unchanged and every name fits the original DT_STRSZ. The ordinary printer reports the requested text, the application loads the alternate provider, and repeating the real setter preserves all bytes. Changing only the tag yields the same process and print results but leaves an unterminated linked table. Changing only its size leaves the original provider selected and admits the ordinary 4a stored setter.

The comparison used source `4a467e7fd61ac6c7df87a3e1ff39b3d6fb9441c3` and native SHA-256 `c4eda21558c9ede7a5bb63516b2b2999fa7c0e21a6b807cc9314dbf3370248e6`. In 128 earlier normal cases B and 5bc accepted 95. The 4a editor accepts 94. It recovers the desired native provider in one decoy repeat that previously lost it. The outer aggregate includes set and remove, the earlier B controls and semantic outcomes as recorded in normal.json.gz. A whole-suite result is a separate gate.

The final project build ran all 205 Lake jobs. The initial manual source-reverse preclear selected zero modules because the pathspec was relative to the Lean subdirectory. Lake rebuilt the changed sources and their dependents. An independent audit then matched the compile-time source and artifact records for all 5,466 bound dependencies across 41 fresh and 62 inherited modules. bindings.json and cost.json preserve the actual counts.

For a fresh comparison, generate the baseline normalB and extended fixture sets with the original native-common-pools controls, including its alternate provider. Run the following in an AArch64 environment with corresponding APT and editor. `normalB/1540-input-section-exact/set` must be the historical B output. The witness script verifies the original hash. Pass distinct new output directories to both replayers.

```sh
python3 contrast.py --reference "$cases" --editor "$editor" --out "$new_grid"
case_dir="$cases/normalB/1540-input-section-exact"
python3 witness.py --source "$case_dir/source" --old "$case_dir/set" --world "$cases/normalB" --editor "$editor" --out "$new_files"
python3 versions.py "$case_dir/source" "$case_dir/set" "$new_files/both"
```

Probe.lean and RoleNames.lean use the actual production readers. Pass a reference with independently verified names and the desired RUNPATH, followed by each file to observe. The TSVs compare the original, historical output, and both one-factor controls and their combination. These finite observations characterize this fixture and the specific refusal. They leave general source admission and a public construction theorem open.

A four-input intervention in owners.py makes the existing opaque OS program select one physical byte. Selecting the low byte of the section size observes 0 becoming 16, while its neighboring byte stays 2. Selecting the low path-tag byte observes 0 becoming 29, while its neighbor stays 0. All eight original and edited processes run, selecting APT 2.8.4 before and 9.7.6 after. An editor promising this payload must license both writes against the elected original bytes. Equal intersections admit the proposed layout. These observations concern the program's file payload; the intervention deliberately leaves its virtual address independent.

The ordinary 5bc setter accepts both adjacent-equal controls, refuses the changed section-size byte, and accepts the changed tag byte while its opaque client changes from 0 to 29. The 4a setter refuses all four before publication with its linked-pool ownership diagnostic. owner-baselines.json distinguishes the original protected-header policy from an additional obligation to preserve the other program's file payload at the DYNAMIC tag.

capacity.py varies linked section size and the runtime file and memory sizes independently on fourteen header-only APT inputs. The existing 4a command accepts the two already-roomy linked declarations at 528 and 544 bytes. It declines the other twelve, including the viable 512-byte linked table with a whole following stop inside both runtime bounds. The inputs with partial linked sections or runtime records discriminate validity policies from placement capacity. See capacity-4a.json for each source launch, disposition and destination.
