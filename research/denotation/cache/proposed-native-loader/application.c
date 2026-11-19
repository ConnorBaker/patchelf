#define _GNU_SOURCE
#include <stdio.h>
#include <dlfcn.h>
#include <link.h>
extern const char *request_version(void);
int main(void){
 void *handle = dlopen("libz.so.1",RTLD_LAZY|RTLD_NOLOAD);
 struct link_map *loaded;
 if (!handle || dlinfo(handle, RTLD_DI_LINKMAP, &loaded)) return 2;
 printf("value=%s\nprovider=%s\n", request_version(),loaded->l_name);
 return 0;
}
