set -eu
T=$PWD
export PATH="$SDK/bin:$PATH" LEAN_PATH="$T/run:$LOWER"
lean -DwarningAsError=true -o run/Adjacent.olean Adjacent.lean
(cd model/lean && lean -DwarningAsError=true -o "$T/run/Patchelf/CLI/Flags.olean" Patchelf/CLI/Flags.lean && lean -DwarningAsError=true -o "$T/run/Patchelf/Main.olean" Patchelf/Main.lean)
leanchecker Adjacent
