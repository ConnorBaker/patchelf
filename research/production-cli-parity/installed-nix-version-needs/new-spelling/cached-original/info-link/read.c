#include <fcntl.h>
#include <gelf.h>
#include <stdio.h>
#include <unistd.h>
int main(int argc,char **argv) {
  if(argc!=2 || elf_version(EV_CURRENT)==EV_NONE) return 2;
  int fd=open(argv[1],O_RDONLY);
  Elf *elf=elf_begin(fd,ELF_C_READ,0);
  size_t names;
  if(!elf || elf_getshdrstrndx(elf,&names)) return 2;
  Elf_Scn *s=elf_getscn(elf,31);
  GElf_Shdr h,r;
  if(!s || !gelf_getshdr(s,&h)) return 2;
  Elf_Data *d=elf_rawdata(s,NULL);
  if(!d || !d->d_size) return 2;
  printf("flags=0x%lx info=%u first=%u",(unsigned long)h.sh_flags,h.sh_info,((unsigned char*)d->d_buf)[0]);
  if(h.sh_flags&SHF_INFO_LINK){
    if(!h.sh_info) printf(" absent");
    else if(gelf_getshdr(elf_getscn(elf,h.sh_info),&r)) printf(" owner=%s type=%u",elf_strptr(elf,names,r.sh_name),r.sh_type);
    else printf(" invalid");
  }
  size_t count; if(elf_getphdrnum(elf,&count)) return 2;
  for(size_t i=0;i<count;i++) {
    GElf_Phdr q; if(!gelf_getphdr(elf,(int)i,&q)) return 2;
    if(q.p_type==0x60000042 && q.p_filesz==1) {
      unsigned char value; if(pread(fd,&value,1,(off_t)q.p_offset)!=1) return 2;
      printf(" program-byte=%u",value);
    }
  }
  puts("");elf_end(elf);close(fd);return 0;
}
