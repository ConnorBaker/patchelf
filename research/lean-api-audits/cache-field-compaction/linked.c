#include <fcntl.h>
#include <gelf.h>
#include <stdint.h>
#include <stdio.h>
#include <unistd.h>

/* Resolve the requested private row through the section table and read the
   independent OS program's first physical byte. */
int main(int argc, char **argv) {
  if (argc != 2 || elf_version(EV_CURRENT) == EV_NONE) return 2;
  int fd = open(argv[1], O_RDONLY);
  Elf *elf = elf_begin(fd, ELF_C_READ, 0);
  if (!elf) return 2;
  size_t count, names;
  if (elf_getphdrnum(elf, &count) || elf_getshdrstrndx(elf, &names)) return 3;
  for (size_t i = 0; i < count; ++i) {
    GElf_Phdr ph;
    if (!gelf_getphdr(elf, i, &ph)) return 4;
    if (ph.p_type != 0x60000042 || !ph.p_filesz) continue;
    uint8_t byte;
    if (pread(fd, &byte, 1, ph.p_offset) != 1) return 5;
    printf("program=%u ", byte);
  }
  Elf_Scn *sec = NULL;
  while ((sec = elf_nextscn(elf,sec))) {
    GElf_Shdr h, ref;
    if (!gelf_getshdr(sec,&h)) return 6;
    if (h.sh_type != 0x80000042 || !(h.sh_flags & SHF_INFO_LINK)) continue;
    if (!gelf_getshdr(elf_getscn(elf,h.sh_info),&ref)) return 7;
    printf("row=%zu ref=%u kind=%u name=%s\n",elf_ndxscn(sec),h.sh_info,ref.sh_type,
           elf_strptr(elf,names,ref.sh_name));
  }
  elf_end(elf);close(fd);return 0;
}
