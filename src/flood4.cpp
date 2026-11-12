// rank-4 quiver flood by max-entry level. usage: flood4 R cap [nodelimit] [stride offset]
// for every canonical connected seed with max|entry| == R: explore the unlabeled mutation
// graph through quivers with max entry <= L for L = R..cap; report the largest L at which a
// new quiver with max entry <= R became reachable (= worst M-pass from the seed).
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
typedef array<int,6> Q;
static int PI[4][4];
static int perms[24][4];
static int pmap[24][6], psgn[24][6];
struct H { size_t operator()(const Q&q) const { size_t h=1469598103934665603ULL; for(int x:q){h^=(size_t)(x+1000003); h*=1099511628211ULL;} return h; } };
static inline Q mutate(const Q&q,int k){
  int m[4][4];
  int p=0; for(int i=0;i<4;i++){m[i][i]=0; for(int j=i+1;j<4;j++){m[i][j]=q[p]; m[j][i]=-q[p]; p++;}}
  Q r; p=0;
  for(int i=0;i<4;i++) for(int j=i+1;j<4;j++){
    int v;
    if(i==k||j==k) v=-m[i][j];
    else { int a=m[i][k], b=m[k][j]; v=m[i][j]; if(a>0&&b>0) v+=a*b; else if(a<0&&b<0) v-=a*b; }
    r[p++]=v; }
  return r; }
static inline int Mx(const Q&q){int m=0; for(int x:q) m=max(m,abs(x)); return m;}
static inline Q canon(const Q&q){
  Q best; bool first=true;
  for(int s=0;s<24;s++){ Q r; for(int p=0;p<6;p++) r[p]=psgn[s][p]*q[pmap[s][p]];
    if(first||r<best){best=r; first=false;} }
  return best; }
static bool connected(const Q&q){
  int m[4][4]; int p=0; for(int i=0;i<4;i++){m[i][i]=0; for(int j=i+1;j<4;j++){m[i][j]=q[p]; m[j][i]=q[p]; p++;}}
  bool seen[4]={1,0,0,0}; int st[4]={0}, sp=1, cnt=1;
  while(sp){int i=st[--sp]; for(int j=0;j<4;j++) if(m[i][j]&&!seen[j]){seen[j]=1; st[sp++]=j; cnt++;}}
  return cnt==4; }
int main(int argc,char**argv){
  int R=atoi(argv[1]), cap=atoi(argv[2]); long limit= argc>3? atol(argv[3]) : 3000000;
  int stride= argc>4? atoi(argv[4]):1, offset= argc>5? atoi(argv[5]):0;
  { int p=0; for(int i=0;i<4;i++) for(int j=i+1;j<4;j++){PI[i][j]=p; PI[j][i]=p; p++;} }
  { int a[4]={0,1,2,3}; int s=0; do{ for(int i=0;i<4;i++) perms[s][i]=a[i];
      int p=0; for(int i=0;i<4;i++) for(int j=i+1;j<4;j++){ int x=a[i], y=a[j]; pmap[s][p]=PI[x][y]; psgn[s][p]= x<y?1:-1; p++; }
      s++; } while(next_permutation(a,a+4)); }
  vector<Q> seeds;
  { Q q; int idx=0; function<void(int)> rec=[&](int p){ if(p==6){ if(Mx(q)==R&&connected(q)&&canon(q)==q){ if(idx%stride==offset) seeds.push_back(q); idx++; } return; }
      for(int v=-R;v<=R;v++){q[p]=v; rec(p+1);} }; rec(0); }
  unordered_set<Q,H> done; mutex mu;
  struct Res{ int pass; Q seed, wit; long nodes; int nlow; bool trunc; };
  vector<Res> results;
  #pragma omp parallel for schedule(dynamic,1)
  for(size_t si=0; si<seeds.size(); si++){
    Q seed=seeds[si];
    { lock_guard<mutex> g(mu); if(done.count(seed)) continue; }
    unordered_set<Q,H> vis; vector<vector<Q>> pend(cap+1); vis.insert(seed); pend[R].push_back(seed);
    int pass=R; Q wit=seed; int nlow=0; bool trunc=false; vector<Q> low;
    for(int L=R; L<=cap && !trunc; L++){
      vector<Q> st; st.swap(pend[L]);
      while(!st.empty()){
        Q q=st.back(); st.pop_back();
        if(Mx(q)<=R){ nlow++; low.push_back(q); if(L>pass){pass=L; wit=q;} }
        for(int k=0;k<4;k++){ Q r=canon(mutate(q,k)); int m=Mx(r); if(m>cap) continue;
          if(vis.insert(r).second){ if(m<=L) st.push_back(r); else pend[m].push_back(r); } }
        if((long)vis.size()>limit){trunc=true; break;}
      }
    }
    { lock_guard<mutex> g(mu); for(auto&x:low) if(Mx(x)==R) done.insert(x);
      results.push_back({pass,seed,wit,(long)vis.size(),nlow,trunc}); }
  }
  sort(results.begin(),results.end(),[](const Res&a,const Res&b){return a.pass>b.pass;});
  long ntr=0; for(auto&r:results) ntr+=r.trunc;
  printf("R %d cap %d seeds %zu classes-run %zu truncated %ld\n",R,cap,seeds.size(),results.size(),ntr);
  map<int,int> hist; for(auto&r:results) hist[r.pass]++;
  printf("pass histogram:"); for(auto&h:hist) printf(" %d:%d",h.first,h.second); printf("\n");
  for(size_t i=0;i<results.size()&&i<8;i++){ auto&r=results[i];
    printf("pass %d seed (%d,%d,%d,%d,%d,%d) wit (%d,%d,%d,%d,%d,%d) nodes %ld nlow %d%s\n",r.pass,
      r.seed[0],r.seed[1],r.seed[2],r.seed[3],r.seed[4],r.seed[5],r.wit[0],r.wit[1],r.wit[2],r.wit[3],r.wit[4],r.wit[5],r.nodes,r.nlow,r.trunc?" TRUNC":""); }
}
