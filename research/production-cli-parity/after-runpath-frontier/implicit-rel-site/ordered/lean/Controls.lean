import OrderedRelative
open I386CountedRelative
def memory (bs : List UInt8) : Memory := fun i => bs[i]?.getD 0
def projection (m : Memory) : List UInt8 := (List.range 8).map m
-- actual guest normal-00, prefix 0, source/target 0, file fd8a60019602e6fe95195650eb671847384cd301d221c2dd7296f61306486c77
example : let r := run 4194304 [] (memory [120,86,52,18,212,195,178,161]);
    r.1 = [] ∧ projection r.2 = [120,86,52,18,212,195,178,161] := by decide
-- actual guest normal-00, prefix 0, source/target 1, file 3f0a38d18e78e731f9230867a3daa5f0d5eef35a6f96516734bcc293af801d22
example : let r := run 4194304 [] (memory [120,86,52,18,212,195,178,161]);
    r.1 = [] ∧ projection r.2 = [120,86,52,18,212,195,178,161] := by decide
-- actual guest normal-00, prefix 1, source/target 0, file ef987ece3c28aca657fcb3144783e31189a6d49617f44a9c3d77af9e2e146664
example : let r := run 4194304 [0] (memory [120,86,52,18,212,195,178,161]);
    r.1 = [305419896] ∧ projection r.2 = [120,86,116,18,212,195,178,161] := by decide
-- actual guest normal-00, prefix 1, source/target 1, file 2d26675936f8fca3eebe62ed7f879a18af1c0ce68e32cb0665aa5183450c8a1f
example : let r := run 4194304 [0] (memory [120,86,52,18,212,195,178,161]);
    r.1 = [305419896] ∧ projection r.2 = [120,86,116,18,212,195,178,161] := by decide
-- actual guest normal-00, prefix 2, source/target 0, file 5664b9b1270e00a6f232a85fa4f7970d181773d6001f826a59675f7cb8e3d8db
example : let r := run 4194304 [0,0] (memory [120,86,52,18,212,195,178,161]);
    r.1 = [305419896,309614200] ∧ projection r.2 = [120,86,180,18,212,195,178,161] := by decide
-- actual guest normal-00, prefix 2, source/target 1, file e5eea80642d0c590fc7e223a71c05dbfe941b0f55717ed628f7e484e0f5b8c06
example : let r := run 4194304 [0,0] (memory [120,86,52,18,212,195,178,161]);
    r.1 = [305419896,309614200] ∧ projection r.2 = [120,86,180,18,212,195,178,161] := by decide
-- actual guest normal-02, prefix 0, source/target 0, file 429bee9dd2bb1d45e101ec655d8ba4ed7629a261fd97b254df6fcda6eea9522b
example : let r := run 4194304 [] (memory [120,86,52,18,212,195,178,161]);
    r.1 = [] ∧ projection r.2 = [120,86,52,18,212,195,178,161] := by decide
-- actual guest normal-02, prefix 0, source/target 1, file 006a0a1b18efd4e6c387ed72d42718b3e3d50427c7bfbc196bcf8dd7daef3a57
example : let r := run 4194304 [] (memory [120,86,52,18,212,195,178,161]);
    r.1 = [] ∧ projection r.2 = [120,86,52,18,212,195,178,161] := by decide
-- actual guest normal-02, prefix 1, source/target 0, file 9dbc5c91527e8db563569aab3e489c4b6aada7540f389078f577b9112288cc49
example : let r := run 4194304 [0] (memory [120,86,52,18,212,195,178,161]);
    r.1 = [305419896] ∧ projection r.2 = [120,86,116,18,212,195,178,161] := by decide
-- actual guest normal-02, prefix 1, source/target 1, file 2e41af8c8c46e5e7bfbf5264ad7f48b94fe215473c391dda07d3376c2e630e0a
example : let r := run 4194304 [0] (memory [120,86,52,18,212,195,178,161]);
    r.1 = [305419896] ∧ projection r.2 = [120,86,116,18,212,195,178,161] := by decide
-- actual guest normal-02, prefix 2, source/target 0, file b2ba9258441ad8fff3631a63a971618b7fb7f346f19b621c48b4179e70044952
example : let r := run 4194304 [0,2] (memory [120,86,52,18,212,195,178,161]);
    r.1 = [305419896,3285455476] ∧ projection r.2 = [120,86,116,18,20,196,178,161] := by decide
-- actual guest normal-02, prefix 2, source/target 1, file 01840b1970bf862af694455ea9b89770ed21f3a6bc3d133f8945ac1f235b2be5
example : let r := run 4194304 [0,2] (memory [120,86,52,18,212,195,178,161]);
    r.1 = [305419896,3285455476] ∧ projection r.2 = [120,86,116,18,20,196,178,161] := by decide
-- actual guest split-00, prefix 0, source/target 0, file c08c7a6ae8a1d3db6a028271c4f93b3c8c7dd92f54588391cd37b5c9f6cfe7df
example : let r := run 4194304 [] (memory [52,127,0,0,0,0,0,0]);
    r.1 = [] ∧ projection r.2 = [52,127,0,0,0,0,0,0] := by decide
-- actual guest split-00, prefix 0, source/target 1, file 563b9fc42b22ed7bbdaef830c802f4f5b21163864215c26e7ea6d7fc650d2c6c
example : let r := run 4194304 [] (memory [52,127,0,0,0,0,0,0]);
    r.1 = [] ∧ projection r.2 = [52,127,0,0,0,0,0,0] := by decide
-- actual guest split-00, prefix 1, source/target 0, file 56fc686dc0299667be0f9aae85f8e27d680a81295bc2f8c6a5ef43f9f4f6dadb
example : let r := run 4194304 [0] (memory [52,127,0,0,0,0,0,0]);
    r.1 = [32564] ∧ projection r.2 = [52,127,64,0,0,0,0,0] := by decide
-- actual guest split-00, prefix 1, source/target 1, file d9902165c05bc37b1f073fd69ef4d9f74bf072f8dd3e1a1a5078bb4a3c0137f5
example : let r := run 4194304 [0] (memory [52,127,0,0,0,0,0,0]);
    r.1 = [32564] ∧ projection r.2 = [52,127,64,0,0,0,0,0] := by decide
-- actual guest split-00, prefix 2, source/target 0, file 28a38b8d0a474c582189319efc711a05c0d64797c5bccc6c8824a93f9f8a5691
example : let r := run 4194304 [0,0] (memory [52,127,0,0,0,0,0,0]);
    r.1 = [32564,4226868] ∧ projection r.2 = [52,127,128,0,0,0,0,0] := by decide
-- actual guest split-00, prefix 2, source/target 1, file 997143df05bce784978df8db44cff42a018800c42e28ccf5124916f0f302a5ba
example : let r := run 4194304 [0,0] (memory [52,127,0,0,0,0,0,0]);
    r.1 = [32564,4226868] ∧ projection r.2 = [52,127,128,0,0,0,0,0] := by decide
-- actual guest split-02, prefix 0, source/target 0, file 1857b96c5882352ee245654c4aca038e3da79b46d607e425b78a2cb2c41fb580
example : let r := run 4194304 [] (memory [52,127,0,0,0,0,0,0]);
    r.1 = [] ∧ projection r.2 = [52,127,0,0,0,0,0,0] := by decide
-- actual guest split-02, prefix 0, source/target 1, file fae2e5a82398bb9bfaf9e86a2f6ae3d99c4765a6c5932c1d4ad361343d3aa798
example : let r := run 4194304 [] (memory [52,127,0,0,0,0,0,0]);
    r.1 = [] ∧ projection r.2 = [52,127,0,0,0,0,0,0] := by decide
-- actual guest split-02, prefix 1, source/target 0, file 0cd6cbc5a293626ba40a418b1ecb44a3b13f2ebc8c6816dc363c445bea733cfc
example : let r := run 4194304 [0] (memory [52,127,0,0,0,0,0,0]);
    r.1 = [32564] ∧ projection r.2 = [52,127,64,0,0,0,0,0] := by decide
-- actual guest split-02, prefix 1, source/target 1, file e007ce940038b9783fc29f42017b5ec62e90cd05f7437ba340c532bd85f45fdf
example : let r := run 4194304 [0] (memory [52,127,0,0,0,0,0,0]);
    r.1 = [32564] ∧ projection r.2 = [52,127,64,0,0,0,0,0] := by decide
-- actual guest split-02, prefix 2, source/target 0, file 2f98a36d3b92be762e107005d6f339759b9be0ec8da99a1c0e723bd51bde6530
example : let r := run 4194304 [0,2] (memory [52,127,0,0,0,0,0,0]);
    r.1 = [32564,64] ∧ projection r.2 = [52,127,64,0,64,0,0,0] := by decide
-- actual guest split-02, prefix 2, source/target 1, file 5abca68449ff0fb0a95cbca35d4ccb14b88dbe181b2ab18742c32145e089bccf
example : let r := run 4194304 [0,2] (memory [52,127,0,0,0,0,0,0]);
    r.1 = [32564,64] ∧ projection r.2 = [52,127,64,0,64,0,0,0] := by decide
-- actual guest carry-01, prefix 0, source/target 0, file 51b6a5e7f0f26807f6caa106942af9d51146c2017a614908c74423229726ddd9
example : let r := run 4194304 [] (memory [120,86,255,255,212,195,178,161]);
    r.1 = [] ∧ projection r.2 = [120,86,255,255,212,195,178,161] := by decide
-- actual guest carry-01, prefix 0, source/target 1, file a72c95e0902b1188afca9958bfe948ccbd701d510e406e871a416a9c75578ead
example : let r := run 4194304 [] (memory [120,86,255,255,212,195,178,161]);
    r.1 = [] ∧ projection r.2 = [120,86,255,255,212,195,178,161] := by decide
-- actual guest carry-01, prefix 1, source/target 0, file 1abebc4d29d437a79a1fea9f04a3db31ece624a81707c328ae9e715dcb566573
example : let r := run 4194304 [0] (memory [120,86,255,255,212,195,178,161]);
    r.1 = [4294923896] ∧ projection r.2 = [120,86,63,0,212,195,178,161] := by decide
-- actual guest carry-01, prefix 1, source/target 1, file d42a9ae8deac1a3d1c50c476abf925ba196463fd7c707053f2dc4a5f1b4d85fb
example : let r := run 4194304 [0] (memory [120,86,255,255,212,195,178,161]);
    r.1 = [4294923896] ∧ projection r.2 = [120,86,63,0,212,195,178,161] := by decide
-- actual guest carry-01, prefix 2, source/target 0, file cd71b66b20b8a27b2dcc07cae74bc25af32c6f7ab6942ab94918f687e2f433e5
example : let r := run 4194304 [0,1] (memory [120,86,255,255,212,195,178,161]);
    r.1 = [4294923896,3556786006] ∧ projection r.2 = [120,86,63,64,212,195,178,161] := by decide
-- actual guest carry-01, prefix 2, source/target 1, file 3622a7df6d10246b236705ef5e93be2ae7813461a123a58ca43d5a9b19d8185b
example : let r := run 4194304 [0,1] (memory [120,86,255,255,212,195,178,161]);
    r.1 = [4294923896,3556786006] ∧ projection r.2 = [120,86,63,64,212,195,178,161] := by decide
-- actual guest carry-10, prefix 0, source/target 0, file 4458dd9005a0bfdd4d28101e61cc8694df57be9f04a411450aed4f8bf6643d14
example : let r := run 4194304 [] (memory [120,86,255,255,212,195,178,161]);
    r.1 = [] ∧ projection r.2 = [120,86,255,255,212,195,178,161] := by decide
-- actual guest carry-10, prefix 0, source/target 1, file e6b2fd73e43607d0e830c7c71d7339d94c3970e006ac4411a23edfeb7bd33531
example : let r := run 4194304 [] (memory [120,86,255,255,212,195,178,161]);
    r.1 = [] ∧ projection r.2 = [120,86,255,255,212,195,178,161] := by decide
-- actual guest carry-10, prefix 1, source/target 0, file 8dbfce00412786e6cd4acf89c34955e25827083877fad1677cd9778d5615afbd
example : let r := run 4194304 [1] (memory [120,86,255,255,212,195,178,161]);
    r.1 = [3573546838] ∧ projection r.2 = [120,86,255,63,213,195,178,161] := by decide
-- actual guest carry-10, prefix 1, source/target 1, file aaea73720c461df87f259a6c3aaf5ef7b017c893b06b7c969adca72b5fbe0b7f
example : let r := run 4194304 [1] (memory [120,86,255,255,212,195,178,161]);
    r.1 = [3573546838] ∧ projection r.2 = [120,86,255,63,213,195,178,161] := by decide
-- actual guest carry-10, prefix 2, source/target 0, file d4400e100387b380d22f4e7ddfa00bedfbdc5471def405ae78b36e5394c397b7
example : let r := run 4194304 [1,0] (memory [120,86,255,255,212,195,178,161]);
    r.1 = [3573546838,1073698424] ∧ projection r.2 = [120,86,63,64,213,195,178,161] := by decide
-- actual guest carry-10, prefix 2, source/target 1, file 00c15b1bd2312f5fc873d3e0cfc0a6861a6150b43606f8aae1caa1cd6a99fc67
example : let r := run 4194304 [1,0] (memory [120,86,255,255,212,195,178,161]);
    r.1 = [3573546838,1073698424] ∧ projection r.2 = [120,86,63,64,213,195,178,161] := by decide
