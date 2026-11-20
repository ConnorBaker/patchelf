#include <dlfcn.h>
#include <stdio.h>
int main(int argc,char **argv){
 if(argc!=2)return 2;
 void *h=dlopen(argv[1],RTLD_NOW|RTLD_LOCAL);if(!h)return 3;
 void (*f)(void)=(void(*)(void))dlsym(h,"stub");if(!f)return 4;
 f();puts("stub returned");return dlclose(h);
}
