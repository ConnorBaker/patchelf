/* Call the unmodified proposal functions on a bounded, singly mapped ELF32
   fixture. The final argument supplies one already-expanded path component. */
#include <elf.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdbool.h>
#include <string.h>
#include <assert.h>
#define ElfW(kind) Elf32_##kind
#define ELF_NOTE_NIXOS "NixOS"
#define NT_NIXOS_LD_CACHE 0x63a86cb6
#define powerof2(x) (((x)&((x)-1)) == 0)
struct r_search_path_elem { char *dirname; size_t dirnamelen; };
struct r_search_path_struct {struct r_search_path_elem **dirs;};
struct link_map {
  Elf32_Phdr *l_phdr; size_t l_phnum; uintptr_t l_addr;
  const char *l_nixos_resolve_cache; signed char l_nixos_runpath_stable;
  void *l_info[DT_RUNPATH+1]; struct r_search_path_struct l_runpath_dirs;
};
static bool cache_rpath(struct link_map *m, struct r_search_path_struct *s,int tag,const char *label) {
  assert(tag==DT_RUNPATH && !strcmp(label,"RUNPATH")); return s->dirs != NULL;
}
#include "consumer.inc"
int main(int argc,char **argv) {
  assert(argc==3);
  FILE *fp=fopen(argv[1],"rb"); assert(fp); fseek(fp,0,SEEK_END);
  size_t len=ftell(fp); rewind(fp); unsigned char *file=malloc(len);
  assert(fread(file,1,len,fp)==len); fclose(fp);
  Elf32_Ehdr *h=(void*)file;
  assert(h->e_ident[EI_CLASS]==ELFCLASS32 && h->e_ident[EI_DATA]==ELFDATA2LSB);
  assert(h->e_machine==EM_MIPS && h->e_phoff+h->e_phnum*sizeof(Elf32_Phdr)<=len);
  Elf32_Phdr *ph=(void*)(file+h->e_phoff); uint32_t high=0; Elf32_Phdr *dyn=NULL;
  for(int i=0;i<h->e_phnum;i++){if(ph[i].p_type==PT_DYNAMIC)dyn=ph+i;
    if(ph[i].p_type==PT_LOAD && ph[i].p_vaddr+ph[i].p_memsz>high)high=ph[i].p_vaddr+ph[i].p_memsz;}
  assert(high && high<32*1024*1024);
  unsigned char *mem=calloc(1,high); assert(mem);
  for(int i=0;i<h->e_phnum;i++)if(ph[i].p_type==PT_LOAD){
    assert((size_t)ph[i].p_offset+ph[i].p_filesz<=len);
    assert((size_t)ph[i].p_vaddr+ph[i].p_filesz<=high);
    memcpy(mem+ph[i].p_vaddr,file+ph[i].p_offset,ph[i].p_filesz);}
  struct link_map m={.l_phdr=ph,.l_phnum=h->e_phnum,.l_addr=(uintptr_t)mem};
  struct r_search_path_elem e={argv[2],strlen(argv[2])};
  struct r_search_path_elem *dirs[]={&e,NULL}; m.l_runpath_dirs.dirs=dirs;
  assert(dyn); Elf32_Dyn *rows=(void*)(mem+dyn->p_vaddr);
  for(size_t j=0;j<dyn->p_filesz/sizeof(*rows) && rows[j].d_tag!=DT_NULL;j++){
    if(rows[j].d_tag==DT_RUNPATH)m.l_info[DT_RUNPATH]=rows+j;}
  printf("gate=%d\n",_dl_nixos_cache_runpath_stable(&m));
  for(const char **k=(const char *[]){"libc.so.6","libfoo.so","libbar.so",NULL};*k;k++){
    const char *s=_dl_lookup_nixos_cache(&m,*k); printf("%s %s\n",*k,s?s:"MISS");}
}
