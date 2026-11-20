#include <unistd.h>
#include <stdlib.h>
int main(int argc, char **argv) {
 char **v = calloc(argc+4, sizeof *v);
 v[0] = QEMU; v[1] = "-L"; v[2] = ROOT; v[3] = ROOT "/lib/ld-linux-x86-64.so.2";
 for (int i=1;i<argc;i++) v[3+i]=argv[i];
 execv(v[0],v);return 127;
}
