#include <stdio.h>
extern int pkg(void);
extern const unsigned char retained_hash[32];
int main(void) { printf("%d ",pkg()); fwrite(retained_hash,1,32,stdout); putchar(10); return 0; }
