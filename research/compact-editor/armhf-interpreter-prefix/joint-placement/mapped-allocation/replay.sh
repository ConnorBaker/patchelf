#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(git -C "$here" rev-parse --show-toplevel)
tool=$(realpath "${1:?Lean 4.29.1 bin directory}")
bin=$(realpath "${2:?native patchelf at 10298194e}")
base=10298194e63749b5b5d197b87b43b1e38c26295b
temp=$(mktemp -d)
trap 'rm -rf -- "$temp"' EXIT
cd "$temp"
export PATH="$tool:$PATH" LEAN_PATH=.
lean --version | grep -F 'version 4.29.1,'
echo "19d131f2c6fe680714cd17bff5c567dad9bad2585b31f5b1b39769657d2dc276  $bin" | sha256sum -c
mkdir Editor
for name in Header StringPool Section Versions Dynamic Interpreter; do
  git -C "$repo" show "$base:editor/Editor/$name.lean" > "Editor/$name.lean"
  lean -DwarningAsError=true -o "Editor/$name.olean" "Editor/$name.lean"
done
for name in Mapped LastMapping MappedCases; do
  cp "$here/$name.lean" .
  lean -DwarningAsError=true -o "$name.olean" "$name.lean"
  leanchecker "$name"
done
leanchecker --fresh MappedCases
for arch in i386 armhf; do
  git -C "$repo" show "$base:tests/no-rpath-prebuild/no-rpath-$arch" > "$arch"
  opts=(--page-size 4096 --set-interpreter /lib/ld-linux-aarch64.so.1)
  if [[ $arch = i386 ]]; then
    "$bin" "${opts[@]}" --output i386-interp i386
    lean --run MappedCases.lean i386 i386-interp i386-interp
  fi
  "$bin" "${opts[@]}" --set-rpath /foo:/bar:/xxxxxxxxxxxxxxx --output "$arch-combined" "$arch"
  lean --run MappedCases.lean "$arch" "$arch-combined" "$arch-combined"
done
sha256sum -c <<'OUTPUTS'
c144b3d3151427f1ca85397bbd8f772b7f5733d31797d1161cfe9ecbe87c6025  i386-interp
35f849aa02959e1acd5c2c83179ed661fbaa416281c4e5f06403bb4956ef2771  i386-combined
d815cfe18f740254ac7ff62c90e5ff9381a6ddb695d8a94118b4703eb6841f4d  armhf-combined
OUTPUTS
