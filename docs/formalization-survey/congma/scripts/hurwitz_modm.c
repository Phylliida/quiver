/* Signed Hurwitz (braid) orbit of a 4x4 upper unitriangular Gram matrix mod m.
   State: upper entries (01,02,03,12,13,23) mod m.  usage: hurwitz_modm m u01 u02 u03 u12 u13 u23  t01 ... t23
   prints orbit size and whether target lies in the orbit. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int m;
static int idx[4][4];
static long enc(int *u){ long r=0; for(int k=0;k<6;k++) r=r*m+u[k]; return r; }
static void dec(long c,int *u){ for(int k=5;k>=0;k--){ u[k]=c%m; c/=m; } }
static int G(int *u,int i,int j){ return u[idx[i][j]]; }
static void S(int *u,int i,int j,long v){ v%=m; if(v<0) v+=m; u[idx[i][j]]=(int)v; }
int main(int argc,char**argv){
  m=atoi(argv[1]); int a[6],t[6];
  for(int k=0;k<6;k++){ a[k]=((atoi(argv[2+k])%m)+m)%m; t[k]=((atoi(argv[8+k])%m)+m)%m; }
  int k=0; for(int i=0;i<4;i++) for(int j=i+1;j<4;j++) idx[i][j]=k++;
  long N=1; for(int q=0;q<6;q++) N*=m;
  unsigned char *seen=calloc(N,1); long *st=malloc(sizeof(long)*N); long sp=0, cnt=0;
  long s0=enc(a); seen[s0]=1; st[sp++]=s0; cnt=1;
  while(sp){ long c=st[--sp]; int u[6]; dec(c,u);
    for(int g=0; g<10; g++){ int v[6]; memcpy(v,u,sizeof v);
      if(g<6){ int i=g/2, inv=g%2; long cc=G(u,i,i+1);
        S(v,i,i+1,-cc);
        for(int j=0;j<i;j++){ long gi=G(u,j,i), gi1=G(u,j,i+1);
          if(!inv){ S(v,j,i,gi1-cc*gi); S(v,j,i+1,gi); } else { S(v,j,i,gi1); S(v,j,i+1,gi-cc*gi1); } }
        for(int j=i+2;j<4;j++){ long gi=G(u,i,j), gi1=G(u,i+1,j);
          if(!inv){ S(v,i,j,gi1-cc*gi); S(v,i+1,j,gi); } else { S(v,i,j,gi1); S(v,i+1,j,gi-cc*gi1); } }
      } else { int aa=g-6; for(int j=0;j<4;j++){ if(j<aa) S(v,j,aa,-G(u,j,aa)); if(j>aa) S(v,aa,j,-G(u,aa,j)); } }
      long e=enc(v); if(!seen[e]){ seen[e]=1; st[sp++]=e; cnt++; } } }
  printf("m=%d orbit=%ld target_in=%d\n", m, cnt, seen[enc(t)]); return 0; }
