#include <stdio.h>
extern int parcel_loader_probe(void);
int main(void) { int n=parcel_loader_probe(); printf("loader-probe:%d\n",n); return n==73?0:1; }
