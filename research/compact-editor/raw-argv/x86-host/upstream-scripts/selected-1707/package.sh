#!/bin/sh
set -eu
ed=$1
d="/tmp/append-$(basename "$ed")"; mkdir -p "$d/source/resident" "$d/source/new"
cd "$d"
printf '%s\n' 'int answer(void){return 17;}' > provider.c
gcc-13 -shared -fPIC provider.c -Wl,-soname,libguestanswer.so -o source/resident/libguestanswer.so
printf '%s\n' 'int answer(void){return 61;}' > provider.c
gcc-13 -shared -fPIC provider.c -Wl,-soname,libguestanswer.so -o source/new/libguestanswer.so
printf '%s\n' 'extern int answer(void); int selected(void){return answer();}' > library.c
gcc-13 -shared -fPIC library.c -Lsource/resident -lguestanswer '-Wl,-rpath,$ORIGIN/resident' -Wl,-soname,libguestpath.so -o source/libguestpath.so
printf '%s\n' '#include <stdio.h>' 'extern int selected(void); int main(void){printf("%d\n",selected());}' > client.c
gcc-13 client.c -Lsource -lguestpath -Wl,-rpath-link,source/resident '-Wl,-rpath,$ORIGIN' -o source/client
echo "APPEND_ORIGINAL $("$ed" --print-rpath source/libguestpath.so) $(source/client)"
old=$("$ed" --no-clobber-old-sections --print-rpath --add-rpath '$ORIGIN/new' source/libguestpath.so)
test "$old" = '$ORIGIN/resident'
mv source moved
path=$("$ed" --print-rpath moved/libguestpath.so)
test "$path" = '$ORIGIN/resident:$ORIGIN/new'
first=$(moved/client)
mv moved/resident/libguestanswer.so moved/resident/withdrawn
next=$(moved/client)
echo "APPEND_MOVED $old $path $first $next"; test "$first" = 17 && test "$next" = 61
printf '%s\n' 'selected selected' > identity.map
ln moved/libguestpath.so moved/alias.so
touch -d @1000000000 moved/libguestpath.so
before=$(sha256sum moved/alias.so | awk '{print $1}')
"$ed" --rename-dynamic-symbols identity.map moved/alias.so
after=$(sha256sum moved/alias.so | awk '{print $1}')
stamp=$(stat -c%Y moved/libguestpath.so)
echo "IDENTITY_PUBLICATION before=$before after=$after mtime=$stamp guest=$(moved/client)"
test "$stamp" -ne 1000000000 && test "$(moved/client)" = 61
mv moved/new/libguestanswer.so moved/new/withdrawn
failed=0; moved/client >/dev/null 2>&1 || failed=$?
echo "APPEND_WITHDRAWN $failed"; test "$failed" = 127
