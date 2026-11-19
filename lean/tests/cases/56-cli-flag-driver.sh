#!/bin/sh
# Exercise upstream's per-file action order and its argument classes.
set -eu
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
printf 'int main(void) { return 0; }\n' > main.c
"${CC:-cc}" main.c -Wl,-rpath,/before -o sample

# Flags can occur after filenames. Printing precedes setting within the same file.
cp sample left
cp sample right
actual=$("$PATCHELF_BIN" left --set-rpath /after right --print-rpath)
test "$actual" = "$(printf '/before\n/before')"
test "$("$PATCHELF_BIN" --print-rpath left right)" = "$(printf '/after\n/after')"

# RPATH remove beats set; execstack print suppresses set and clear.
original_stack=$("$PATCHELF_BIN" --print-execstack sample)
test "$("$PATCHELF_BIN" --set-execstack --print-execstack --clear-execstack sample)" = "$original_stack"
test "$("$PATCHELF_BIN" --print-execstack sample)" = "$original_stack"
"$PATCHELF_BIN" --remove-rpath --set-rpath /ignored left
test -z "$("$PATCHELF_BIN" --print-rpath left)"

# Runtime arguments from a file preserve a trailing newline. Paths beginning
# with @ remain filenames. Print output and the --output copy are independent.
printf '/literal\n' > path.txt
cp sample @source
"$PATCHELF_BIN" --set-rpath @path.txt @source
"$PATCHELF_BIN" --print-rpath @source > actual
printf '/literal\n\n' > expected
cmp expected actual
(umask 027; "$PATCHELF_BIN" --print-rpath @source --output copied > actual)
cmp copied @source
test "$(stat -c %a copied)" = 750
chmod 640 copied
"$PATCHELF_BIN" --output copied @source
test "$(stat -c %a copied)" = 640

# Later failures leave earlier changes uncommitted on the same file. Prior
# files in a multi-file invocation have already committed.
cp sample clean
if "$PATCHELF_BIN" --set-os-abi Linux --build-resolution-cache --force-rpath clean 2>err; then exit 1; fi
cmp sample clean
if "$PATCHELF_BIN" --output output --print-rpath clean clean 2>err; then exit 1; fi
grep -q -- '--output option only allowed with single input file' err
if "$PATCHELF_BIN" --set-rpath x --add-rpath y clean 2>err; then exit 1; fi
grep -q -- '--set-rpath option not allowed with --add-rpath' err
if "$PATCHELF_BIN" --set-rpath /committed clean missing 2>err; then exit 1; fi
test "$("$PATCHELF_BIN" --print-rpath clean)" = /committed

# Additions are a set of operands in lexicographic order. Repeated flags
# do not add duplicate new occurrences, even if argv order is reversed.
"$PATCHELF_BIN" --add-needed zz --add-needed aa --add-needed zz --output extra sample
"$PATCHELF_BIN" --print-needed extra > extra.names
test "$(head -2 extra.names)" = "$(printf 'aa\nzz')"

# An empty request on a source without a dynamic path preserves every byte.
cp left no-path
"$PATCHELF_BIN" --set-rpath "" --output empty no-path
cmp empty no-path

# A separate debug file retains the section name as NOBITS and prints no line.
if command -v objcopy >/dev/null; then
    objcopy --only-keep-debug sample debug
    "$PATCHELF_BIN" --print-rpath debug > actual
    test ! -s actual
fi
