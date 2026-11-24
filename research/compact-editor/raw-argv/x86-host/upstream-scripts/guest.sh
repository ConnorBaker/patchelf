#!/bin/sh
/bin/busybox mount -t devtmpfs dev /dev
exec </dev/console >/dev/console 2>&1
export PATH=/bin:/usr/bin LC_ALL=C
/bin/busybox --install -s /bin
mount -t proc proc /proc
mount -t sysfs sysfs /sys
chmod 1777 /tmp
cd /tests
echo "GUEST $(uname -srm) $(getconf PAGESIZE)"
gcc-13 --version | head -1
readelf --version | head -1
/lib64/ld-linux-x86-64.so.2 --version | head -1
/src/lean --version
/src/cpp --version
sha256sum /src/lean /src/cpp
make -o Makefile -o Makefile.in -o ../config.status -o ../configure SHELL=/bin/sh CC=gcc-13 CXX=g++-13 main-no-pie main-no-pie-rpath notes-after-interp many-syms-no-pie > /tmp/buildlog 2>&1 || {
  cat /tmp/buildlog; echo FIXTURE_BUILD_FAILED; /bin/busybox poweroff -f; }
grep -E -w 'gcc-13|CCLD' /tmp/buildlog | tail -6
sha256sum main-no-pie main-no-pie-rpath many-syms-no-pie notes-after-interp libfoo.so libbar.so libmany-syms.so
export srcdir=.
run_status() { "$@"; r=$?; echo "STATUS $r"; }
for ed in cpp lean; do
  ln -sf "$ed" /src/patchelf
  for name in executable-header-rewrite executable-page-growth header-load-pht-growth short-first-segment strip-gap-rewrite; do
    sh -e "./$name.sh" >/tmp/out 2>&1; r=$?
    echo "RESULT $ed $name $r"
    head -c 2500 /tmp/out
    if test "$r" -ne 0 && test "$r" -ne 77; then
      sh -ex "./$name.sh" >/tmp/traced 2>&1
      echo "FIRST-STOP $ed $name"
      awk '{print substr($0,1,210)}' /tmp/traced | tail -12
    fi
    file=scratch/$name/main
    if test -f "$file"; then
      echo "OBSERVE $ed $name"
      readelf -lW "$file" | awk '$1=="PHDR" || $1=="DYNAMIC" || $1=="LOAD" {print}'
      interp=$(/src/patchelf --print-interpreter "$file")
      echo "INTERPRETER $interp"
      /src/patchelf --print-rpath "$file" | wc -c
      run_status env LD_LIBRARY_PATH=. "$file"
    fi
  done
  for page in 8192 65536; do
    cp main-no-pie-rpath /tmp/strip-main
    /src/patchelf --page-size "$page" --set-rpath "$(printf '%0800d' 0)" /tmp/strip-main && strip /tmp/strip-main || { echo "STRIP_PREPARATION_REFUSED $ed $page"; continue; }
    size=1600; test "$page" = 65536 && size=16000
    /src/patchelf --set-rpath "$(printf "%0${size}d" 0)" /tmp/strip-main; r=$?
    echo "STRIP_GROW $ed $page $r"
    run_status env LD_LIBRARY_PATH=. /tmp/strip-main
  done
  echo "MOVED $ed"
  mkdir -p /tmp/pack/bin /tmp/pack/lib
  cp main-no-pie /tmp/pack/bin/program
  cp libbar.so libfoo.so /tmp/pack/lib/
  /src/patchelf --set-rpath '$ORIGIN/../lib' /tmp/pack/bin/program && /src/patchelf --set-rpath '$ORIGIN' /tmp/pack/lib/libfoo.so
  echo "PACKAGE_EDIT $?"
  mv /tmp/pack /tmp/relocated
  run_status /tmp/relocated/bin/program
  mv /tmp/relocated/lib/libbar.so /tmp/relocated/lib/bar-away
  run_status /tmp/relocated/bin/program
  mv /tmp/relocated "/tmp/done-$ed"
done
for page in 8192 65536; do
  cp main-no-pie-rpath /tmp/stock
  initial=$(printf '%0800d' 0)
  /src/cpp --page-size "$page" --set-rpath "$initial" /tmp/stock && strip /tmp/stock || { echo "CONTROL_INPUT_FAILED $page"; continue; }
  readelf -lW /tmp/stock | awk '$1=="LOAD"{print $3,$2}' | head -2 > /tmp/origins
  { read -r a x; read -r b y; echo "INPUT_ORIGINS $page $((a-x)) $((b-y))"; } < /tmp/origins
  size=1600; test "$page" = 65536 && size=16000
  next=$(printf "%0${size}d" 0)
  /src/lean --set-rpath "$next" --output /tmp/next /tmp/stock; e=$?
  echo "UPSTREAM_STRIPPED $page $e"
  if test "$e" -eq 0; then
    test "$(/src/cpp --print-rpath /tmp/next)" = "$next"; echo "NEW_PATH $?"
    /src/lean --print-rpath --set-rpath "$next" --output /tmp/listed /tmp/stock >/tmp/printed &&
      test "$(cat /tmp/printed)" = "$initial" && cmp /tmp/next /tmp/listed; echo "PRINT_PARITY $?"
    run_status env LD_LIBRARY_PATH=. /tmp/next
  fi
done
echo X86_CHECK_COMPLETE
/bin/busybox poweroff -f
