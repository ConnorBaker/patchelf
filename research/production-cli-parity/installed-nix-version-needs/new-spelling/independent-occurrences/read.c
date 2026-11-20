#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
int main(int argc,char **argv) {
 if(argc != 3) return 2;
 void *h=dlopen(argv[1],RTLD_NOW|RTLD_LOCAL);
 if (!h) return 3;
 const unsigned char *p=dlsym(h,"stub");
 if (!p) return 4;
 for (long i=0; i<strtol(argv[2],NULL,10); ++i) printf("%02x",p[i]);
 puts("");
 return dlclose(h);
}
