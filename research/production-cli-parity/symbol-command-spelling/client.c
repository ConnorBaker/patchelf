#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
int main(int argc,char **argv){void *p=dlopen(argv[1],RTLD_NOW);if(!p)return 1;int(*keep)(void)=dlvsym(p,"keep","V1");if(!keep)return 2;printf("%d\n",keep());return 0;}
