extern void *dlopen(const char *,int);
extern void *dlvsym(void *,const char *,const char *);
extern const char *dlerror(void);
extern int puts(const char *);
int main(int argc,char **argv) {
 if(argc!=4) return 90;
 void *h=dlopen(argv[1],2);
 if (!h) { puts(dlerror()); return 91; }
 int (*f)(void)=dlvsym(h,argv[2],argv[3]);
 if (!f) {puts(dlerror());return 92;}
 return f();
}
