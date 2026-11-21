# Two remembered DYNAMIC addresses miss the middle edit

The ordinary command adds libfoo.so, then libbar.so, then libfoo.so on three genuine ELF32 LLD executables. The last call succeeds on research variant 72f0f8d52752fb68ac402cac4c29fb5bd9c9b2be. The originally compiled address and the most recent PT_DYNAMIC both read the complete sequence. The fixed address selected after the first edit still reads only libbar.so, libfoo.so and libc.so.6. This occurs with and without a static symbol table.

The three bounds in Third.lean come from the original file, its first output and its second output separately. unsafe-third.log records the actual reopened third outputs. knownroots.log gives the elected addresses at every file in the sequence. The original/first/second addresses for the unstripped C client are 134227376, 134229832 and 134229824. The code in that original binary observes the first of these; the other two are external clients of each successive PT_DYNAMIC location.

First.lean on parent 132155bae recreates the anchored first bytes; Second.lean and Third.lean on the archived research variant exercise the ordinary command. The matching compiler graph and fixture recipe are in the sibling registered-batch packet at a76f3d404. The patch is against that exact product. This is a historical incorrect-success control.
