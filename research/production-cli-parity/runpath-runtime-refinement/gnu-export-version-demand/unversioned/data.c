extern void *dlopen(const char *,int);
extern void *dlsym(void *,const char *);
extern int putchar(int);
int main(int argc,char **args) {
    if (argc != 3) return 90;
    void *dso=dlopen(args[1],2);
    if (!dso) return 91;
    const unsigned char *p=dlsym(dso,args[2]);
    if (!p) return 92;
    for (int i=0;i<3;i++) putchar(p[i]);
    return 0;
}
