#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
int main(int argc,char **argv){
    if(argc!=2) return 1;
    void *handle=dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if(!handle) return 2;
    unsigned __int128 (*convert)(float)=dlvsym(handle, "__fixunssfti", "GCC_3.0");
    if(!convert) return 3;
    unsigned __int128 result=convert(42.0f);
    printf("%llu %llu\n",(unsigned long long)(result >> 64),(unsigned long long)result);
}
