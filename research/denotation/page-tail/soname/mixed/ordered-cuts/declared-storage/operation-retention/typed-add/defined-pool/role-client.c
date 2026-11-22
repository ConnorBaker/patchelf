#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
#include <string.h>
#include <stdint.h>
#ifdef FFI
#include <ffi.h>
static int plus(int a,int b){return a+b;}
#endif
int main(void){
  void *symbol;
#ifdef GCC
  extern __int128 __divti3(__int128,__int128);
  symbol=(void *)__divti3;
  int answer=(int)__divti3(((__int128)1001)<<65,(__int128)7<<65);
  printf("%d\n",answer);
  if(answer!=143)return 1;
#elif FFI
  symbol=(void *)ffi_prep_cif;
  ffi_cif cif;
  ffi_type *types[]={&ffi_type_sint32,&ffi_type_sint32};
  int x=42,y=29;
  void *parameters[]={&x,&y};
  ffi_arg answer=0;
  if(ffi_prep_cif(&cif,FFI_DEFAULT_ABI,2,&ffi_type_sint32,types)!=FFI_OK)return 1;
  ffi_call(&cif,FFI_FN(plus),&answer,parameters);
  printf("%ld\n",(long)answer);
  if(answer!=71)return 1;
#elif ZLIB
  extern unsigned long crc32(unsigned long,const unsigned char *,unsigned int);
  extern const char *zlibVersion(void);
  symbol=(void *)zlibVersion;
  unsigned long sum=crc32(0,(const unsigned char *)"123456789",9);
  printf("%s %08lx\n",zlibVersion(),sum);
  if(sum!=0xcbf43926)return 1;
#elif UUID
  extern int uuid_parse(const char *,unsigned char *);
  extern void uuid_unparse_lower(const unsigned char *,char *);
  symbol=(void *)uuid_parse;
  const char *text="aabbccdd-5467-89ab-babe-cdef01234567";
  unsigned char id[16];char out[37];
  if(uuid_parse(text,id)!=0)return 1;
  uuid_unparse_lower(id,out);
  puts(out);
  if(strcmp(out,text))return 1;
#endif
  Dl_info detail;
  if(!dladdr(symbol,&detail))return 1;
  puts(detail.dli_fname);
  return 0;
}
