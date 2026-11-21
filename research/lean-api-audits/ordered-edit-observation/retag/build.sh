#!/bin/sh
set -eu
# LEAN_PATH points to the exact compiled 912 product. SDK names its SDK root.
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
out=$1
mkdir -p "$out"
cd "$here"
export LEAN_PATH="$out:$LEAN_PATH"
export PATH="$SDK/bin:$PATH"
repo=$(git rev-parse --show-toplevel)
historical=research/production-cli-parity/runpath-runtime-refinement/aarch64-stored-production/current-removal/composition/original-source/native-public-9796/NativeDynamic.lean
git -C "$repo" show "1cb912e81:$historical" | awk '/^theorem read_active /{on=1} /^def sourceEntry /{exit} on' > "$out/body"
{ echo 'import Patchelf.CLI.Flags'; echo 'open Patchelf.Elf'; cat "$out/body"; } > "$out/Active.lean"
(cd "$out" && lean -DwarningAsError=true -o Active.olean Active.lean)
git -C "$repo" show "1cb912e81:research/production-cli-parity/verdef-cleanup/RewriteRange.lean" > "$out/RewriteRange.lean"
(cd "$out" && lean -DwarningAsError=true -o RewriteRange.olean RewriteRange.lean)
lean -DwarningAsError=true -o "$out/Retag.olean" Retag.lean
frames=research/production-cli-parity/nix-occupied-version-slot/interior-application/table-placement/original-gap/source
git -C "$repo" show "1cb912e81:$frames/NativeHeaderFrame.lean" > "$out/NativeHeaderFrame.lean"
{ echo 'import Patchelf.CLI.Flags'; echo 'open Patchelf.Elf'
  git -C "$repo" show "1cb912e81:$frames/FillProof.lean" | sed -n '/^private theorem sectionFrame /,/^private theorem sectionsFrame /p' | sed '$d;s/^private theorem sectionFrame/theorem sectionFrame/'
} > "$out/SectionFrame.lean"
(cd "$out" && lean -DwarningAsError=true -o NativeHeaderFrame.olean NativeHeaderFrame.lean &&
  lean -DwarningAsError=true -o SectionFrame.olean SectionFrame.lean)
lean -DwarningAsError=true -o "$out/Fresh.olean" Fresh.lean
lean -DwarningAsError=true -o "$out/FromFile.olean" FromFile.lean
(cd "$out" && leanchecker FromFile)
