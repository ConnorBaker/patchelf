#define _GNU_SOURCE
#include <dlfcn.h>
#include <elf.h>
#include <fcntl.h>
#include <unistd.h>
#include <stdlib.h>
#include <string.h>
int execve(const char *path,char *const argv[],char *const envp[]) {
  typedef int (*Exec)(const char *,char *const [],char *const []);
  Exec run=(Exec)dlsym(RTLD_NEXT,"execve");
  int fd=open(path,O_RDONLY|O_CLOEXEC); unsigned char b[20]; ssize_t n=fd<0?0:read(fd,b,sizeof b);
  if(fd>=0)close(fd);
  if(n!=20 || memcmp(b,ELFMAG,4) || b[EI_CLASS]!=ELFCLASS64 || b[EI_DATA]!=ELFDATA2LSB || b[18]!=EM_X86_64 || b[19]!=0)
    return run(path,argv,envp);
  size_t i=0;while(argv[i])i++;
  char **v=calloc(i+7,sizeof *v);
  v[0]=QEMU;v[1]="-U";v[2]="LD_PRELOAD";v[3]="-L";v[4]=ROOT;v[5]=(char *)path;
  for(size_t j=1;j<i;j++)v[5+j]=argv[j];
  return run(QEMU,v,envp);
}
