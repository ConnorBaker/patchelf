#include <cstdio>
#include <link.h>
#include <dlfcn.h>
extern "C" int dep_value();
int main() {
  Dl_info image;
  if (!dladdr(_DYNAMIC, &image)) return 90;
  const char *pool=nullptr; size_t size=0, index=0;
  for (const auto *r=_DYNAMIC; r->d_tag!=DT_NULL; ++r) {
    if (r->d_tag==DT_STRTAB) pool=(const char*)r->d_un.d_ptr;
    if (r->d_tag==DT_STRSZ) size=r->d_un.d_val;
    if (r->d_tag==DT_RUNPATH) index=r->d_un.d_val;
  }
  if (!pool || index>=size) return 91;
  // This instruction reads the original gold row even if a fresh tag scan would elect another.
  if (_DYNAMIC[12].d_tag!=DT_STRSZ) return 92;
  auto fixed=*reinterpret_cast<const volatile unsigned char *>(&_DYNAMIC[12].d_un);
  fprintf(stderr,"ROOT %zx %zu %zx %zu %u %s\n",(uintptr_t)_DYNAMIC-(uintptr_t)image.dli_fbase,size,(uintptr_t)pool-(uintptr_t)image.dli_fbase,index,fixed,pool+index);
  try { throw dep_value(); } catch (int v) { printf("%d",v); } return 0;
}
