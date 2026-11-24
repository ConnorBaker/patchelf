#include <elf.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

int main(int argc, char **argv) {
    if (argc!=4) return 2;
    int fd=open(argv[1],O_RDONLY);
    Elf64_Ehdr h;
    if (fd<0 || pread(fd,&h,sizeof h,0)!=sizeof h) return 3;
    Elf64_Shdr rows[h.e_shnum];
    if (pread(fd,rows,sizeof rows,h.e_shoff)!=sizeof rows) return 4;
    Elf64_Shdr names=rows[h.e_shstrndx];
    char strings[names.sh_size];
    if (pread(fd,strings,sizeof strings,names.sh_offset)!=sizeof strings) return 5;
    for (size_t i=0;i<h.e_shnum;++i)
        if (rows[i].sh_name<names.sh_size && !strcmp(strings+rows[i].sh_name,argv[2])) {
            printf("%lu %lu\n",rows[i].sh_offset,rows[i].sh_addr);
            unsigned long origin=strtoul(argv[3],0,0);
            return rows[i].sh_offset!=origin || rows[i].sh_addr!=origin;
        }
    return 6;
}
