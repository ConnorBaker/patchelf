#!/usr/bin/env bash
set -euo pipefail
root=$(git rev-parse --show-toplevel)
study="$root/research/production-cli-parity/interpreter-path/glibc-loader-alias"
old=270e66fca6e6c6a4a3a1e43797547f9dc862aa65
new=e6bc5b5ebd536556dbe919f8af851ea94196403a
module=theory/ElfTheory/Interpreter.lean
cd "$root/theory"
{
  git show "$new:$module" | sed '/^end ElfTheory.Interpreter$/d'
  echo 'namespace Old'
  git show "$old:$module" | sed -n '/^private def directory /,/^private theorem window_congr/{ /^private theorem window_congr/!p; }'
  git show "$old:$module" | sed -n '/^\/-- All requested assignments/,/^\/-- The independently/{ /^\/-- The independently/!p; }'
  echo 'end Old'
  cat "$study/Election.fragment.lean"
} | lake env lean --stdin
