#include <dlfcn.h>
#include <stdio.h>
int main(int argc,char **argv){
  if(argc!=3) return 64;
  void *lib=dlopen(argv[1],RTLD_NOW|RTLD_LOCAL);
  if(!lib){fprintf(stderr,"%s\n",dlerror());return 1;}
  unsigned char *p=dlsym(lib,argv[2]);
  if(!p){fprintf(stderr,"%s\n",dlerror());return 2;}
  printf("%u\n",(unsigned)*p); return 0;
}
