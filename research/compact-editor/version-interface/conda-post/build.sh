set -eu
mkdir -p "$PREFIX/bin" "$PREFIX/lib"
printf '%s\n' 'int package_answer(void){return 73;}' |
    /usr/bin/cc -x c -fPIC -shared -Wl,-soname,libcondaanswer.so.1 -o "$PREFIX/lib/libcondaanswer.so.1" -
printf '%s\n' 'extern int package_answer(void); int main(void){return package_answer();}' |
    /usr/bin/cc -x c - -x none "$PREFIX/lib/libcondaanswer.so.1" -Wl,-rpath,"$PREFIX/lib" -o "$PREFIX/bin/condaanswer"
"$PREFIX/bin/condaanswer" || test $? -eq 73
