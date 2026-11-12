// flood of the signed braid group orbit B_n^± of an upper unitriangular matrix (n=4), by max-entry level.
// usage: braidflood cap nodelimit u12 u13 u14 u23 u24 u34  < targets (one 6-tuple per line)
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
const int n=4;
typedef array<ll,6> S;
struct H { size_t operator()(const S&q) const { size_t h=1469598103934665603ULL; for(ll x:q){h^=(size_t)(x+1000003); h*=1099511628211ULL;} return h; } };
static inline S canon(const S&s){
  // sign patterns d=(1,d2,d3,d4)
  S best=s; 
  for(int m=1;m<8;m++){ ll d[4]={1,(m&1)?-1:1,(m&2)?-1:1,(m&4)?-1:1}; S r; int p=0;
    for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){ r[p]=d[i]*d[j]*s[p]; p++; }
    if(r<best) best=r; }
  return best; }
static inline bool mv(const S&s,int i,int inv,S&out,ll cap){
  typedef __int128 I; I U[4][4]; int p=0; for(int a=0;a<n;a++){ for(int b=0;b<n;b++) U[a][b]=0; U[a][a]=1; } 
  for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) U[a][b]=s[p++];
  I g[4][4]; for(int a=0;a<n;a++) for(int b=0;b<n;b++) g[a][b]=(a==b);
  I u=U[i][i+1];
  g[i][i]=0; g[i+1][i+1]=0; g[i][i+1]=1; g[i+1][i]=1;
  if(!inv){ g[i][i]=-u; }       // new e_i = e_{i+1} - u e_i ; new e_{i+1} = e_i
  else    { g[i+1][i+1]=-u; }   // new e_i = e_{i+1} ; new e_{i+1} = e_i - u e_{i+1}
  I T[4][4], V[4][4];
  for(int a=0;a<n;a++) for(int b=0;b<n;b++){ I x=0; for(int k=0;k<n;k++) x+=U[a][k]*g[k][b]; T[a][b]=x; }
  for(int a=0;a<n;a++) for(int b=0;b<n;b++){ I x=0; for(int k=0;k<n;k++) x+=g[k][a]*T[k][b]; V[a][b]=x; }
  for(int a=0;a<n;a++) for(int b=0;b<n;b++){ I e=(a==b)?1:0; if(a>=b && V[a][b]!=e){ fprintf(stderr,"not unitriangular!\n"); exit(1);} }
  p=0; for(int a=0;a<n;a++) for(int b=a+1;b<n;b++){ I v=V[a][b]; if(v>cap||v<-cap) return false; out[p++]=(ll)v; }
  return true; }
static inline ll Mx(const S&q){ll m=0; for(ll x:q) m=max(m,llabs(x)); return m;}
int main(int argc,char**argv){
  ll cap=atoll(argv[1]); long limit=atol(argv[2]); S s0; for(int i=0;i<6;i++) s0[i]=atoll(argv[3+i]);
  unordered_set<S,H> targets; { S t; while(scanf("%lld %lld %lld %lld %lld %lld",&t[0],&t[1],&t[2],&t[3],&t[4],&t[5])==6) targets.insert(canon(t)); }
  size_t nt=targets.size(); fprintf(stderr,"targets %zu\n",nt);
  s0=canon(s0);
  typedef pair<ll,S> PS; priority_queue<PS,vector<PS>,greater<PS>> pq;
  unordered_set<S,H> vis; vis.insert(s0); pq.push({Mx(s0),s0});
  ll L=0; ll nextrep=100; size_t popped=0; bool dump=getenv("DUMP_ACYC")!=NULL; if(dump) nextrep=(ll)4e18;
  while(!pq.empty()){
    PS t=pq.top(); pq.pop(); S q=t.second; if(t.first>L) L=t.first; popped++;
    while(L>=nextrep){ printf("level %lld popped %zu\n",nextrep,popped-1); fflush(stdout); nextrep*=10; }
    if(dump){ for(int m=0;m<8;m++){ ll d[4]={1,(m&1)?-1:1,(m&2)?-1:1,(m&4)?-1:1}; bool ok=true; ll a[6]; int p=0;
        for(int i=0;i<n&&ok;i++) for(int j=i+1;j<n;j++){ ll v=d[i]*d[j]*q[p]; if(v>0){ok=false;break;} a[p++]=-v; }
        if(ok){ printf("A %lld %lld %lld %lld %lld %lld\n",a[0],a[1],a[2],a[3],a[4],a[5]); break; } } }
    if(targets.count(q)){ printf("TARGET reached at level %lld: (%lld,%lld,%lld,%lld,%lld,%lld) popped %zu\n",L,q[0],q[1],q[2],q[3],q[4],q[5],popped); targets.erase(q); }
    for(int i=0;i<n-1;i++) for(int inv=0;inv<2;inv++){ S r; if(!mv(q,i,inv,r,cap)) continue; r=canon(r);
      if(vis.insert(r).second) pq.push({Mx(r),r}); }
    if((long)vis.size()>limit){ printf("node limit hit at level %lld nodes %zu\n",L,vis.size()); break; }
  }
  printf("done cap %lld nodes %zu targets reached %zu of %zu\n",cap,vis.size(),nt-targets.size(),nt);
}
