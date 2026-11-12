// rank-N quiver flood by max-entry level (compile with -DN=4 or 5 ...).
// usage: flood R cap [nodelimit] [minM]
// for every canonical connected seed with max|entry| == R (or >= minM): explore the unlabeled
// mutation graph through quivers with max entry <= L for L = R..cap; report the largest L at
// which a new quiver with max entry <= R became reachable (= worst M-pass from the seed).
// Also prints the number of distinct classes (by min low representative) -> cap robustness.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
#ifndef N
#define N 4
#endif
const int NP = N*(N-1)/2;
typedef array<int,NP> Q;
static int PI[N][N];
static vector<array<int,NP>> pmap, psgn;
struct H { size_t operator()(const Q&q) const { size_t h=1469598103934665603ULL; for(int x:q){h^=(size_t)(x+1000003); h*=1099511628211ULL;} return h; } };
static inline Q mutate(const Q&q,int k){
  int m[N][N];
  int p=0; for(int i=0;i<N;i++){m[i][i]=0; for(int j=i+1;j<N;j++){m[i][j]=q[p]; m[j][i]=-q[p]; p++;}}
  Q r; p=0;
  for(int i=0;i<N;i++) for(int j=i+1;j<N;j++){
    int v;
    if(i==k||j==k) v=-m[i][j];
    else { int a=m[i][k], b=m[k][j]; v=m[i][j]; if(a>0&&b>0) v+=a*b; else if(a<0&&b<0) v-=a*b; }
    r[p++]=v; }
  return r; }
static inline int Mx(const Q&q){int m=0; for(int x:q) m=max(m,abs(x)); return m;}
static inline Q canon(const Q&q){
  Q best; bool first=true;
  for(size_t s=0;s<pmap.size();s++){ Q r; for(int p=0;p<NP;p++) r[p]=psgn[s][p]*q[pmap[s][p]];
    if(first||r<best){best=r; first=false;} }
  return best; }
static bool connected(const Q&q){
  int m[N][N]; int p=0; for(int i=0;i<N;i++){m[i][i]=0; for(int j=i+1;j<N;j++){m[i][j]=q[p]; m[j][i]=q[p]; p++;}}
  bool seen[N]={0}; seen[0]=1; int st[N]={0}, sp=1, cnt=1;
  while(sp){int i=st[--sp]; for(int j=0;j<N;j++) if(m[i][j]&&!seen[j]){seen[j]=1; st[sp++]=j; cnt++;}}
  return cnt==N; }
static void pr(const Q&q){ printf("("); for(int p=0;p<NP;p++) printf(p?",%d":"%d",q[p]); printf(")"); }
int main(int argc,char**argv){
  int R=atoi(argv[1]), cap=atoi(argv[2]); long limit= argc>3? atol(argv[3]) : 3000000;
  int minM = argc>4? atoi(argv[4]) : R;
  { int p=0; for(int i=0;i<N;i++) for(int j=i+1;j<N;j++){PI[i][j]=p; PI[j][i]=p; p++;} }
  { int a[N]; for(int i=0;i<N;i++) a[i]=i; do{ array<int,NP> pm, ps;
      int p=0; for(int i=0;i<N;i++) for(int j=i+1;j<N;j++){ int x=a[i], y=a[j]; pm[p]=PI[x][y]; ps[p]= x<y?1:-1; p++; }
      pmap.push_back(pm); psgn.push_back(ps); } while(next_permutation(a,a+N)); }
  vector<Q> seeds;
  { long W=2*R+1; long tot=1; for(int p=0;p<NP;p++) tot*=W;
    #pragma omp parallel
    { vector<Q> loc;
      #pragma omp for schedule(dynamic,4096) nowait
      for(long c=0;c<tot;c++){ Q q; long x=c; for(int p=NP-1;p>=0;p--){ q[p]=(int)(x%W)-R; x/=W; }
        if(q[0]>0) continue;
        int m=Mx(q); if(m<minM) continue; if(!connected(q)) continue; if(canon(q)!=q) continue; loc.push_back(q); }
      #pragma omp critical
      seeds.insert(seeds.end(),loc.begin(),loc.end()); }
    sort(seeds.begin(),seeds.end()); }
  fprintf(stderr,"seeds %zu\n",seeds.size());
  unordered_set<Q,H> done; mutex mu;
  struct Res{ int pass; Q seed, wit, rep; long nodes; int nlow; bool trunc; };
  vector<Res> results;
  #pragma omp parallel for schedule(dynamic,1)
  for(size_t si=0; si<seeds.size(); si++){
    Q seed=seeds[si];
    { lock_guard<mutex> g(mu); if(done.count(seed)) continue; }
    unordered_set<Q,H> vis; vector<vector<Q>> pend(cap+1); vis.insert(seed); int M0=Mx(seed); pend[M0].push_back(seed);
    int pass=M0; Q wit=seed; int nlow=0; bool trunc=false; vector<Q> low;
    for(int L=M0; L<=cap && !trunc; L++){
      vector<Q> st; st.swap(pend[L]);
      while(!st.empty()){
        Q q=st.back(); st.pop_back();
        if(Mx(q)<=R){ nlow++; low.push_back(q); if(L>pass){pass=L; wit=q;} }
        for(int k=0;k<N;k++){ Q r=canon(mutate(q,k)); int m=Mx(r); if(m>cap) continue;
          if(vis.insert(r).second){ if(m<=L) st.push_back(r); else pend[m].push_back(r); } }
        if((long)vis.size()>limit){trunc=true; break;}
      }
    }
    Q rep=seed; pair<int,Q> bk(Mx(seed),seed);
    for(auto&x:low){ pair<int,Q> kx(Mx(x),x); if(kx<bk){bk=kx; rep=x;} }
    { lock_guard<mutex> g(mu); for(auto&x:low) if(Mx(x)>=minM) done.insert(x);
      results.push_back({pass,seed,wit,rep,(long)vis.size(),nlow,trunc}); }
  }
  sort(results.begin(),results.end(),[](const Res&a,const Res&b){return a.pass!=b.pass? a.pass>b.pass : a.seed<b.seed;});
  long ntr=0; set<Q> reps; long maxnodes=0; for(auto&r:results){ ntr+=r.trunc; reps.insert(r.rep); maxnodes=max(maxnodes,r.nodes); }
  printf("N %d R %d cap %d seeds %zu runs %zu distinct-classes %zu truncated %ld maxnodes %ld\n",N,R,cap,seeds.size(),results.size(),reps.size(),ntr,maxnodes);
  map<int,int> hist; set<Q> seenrep; for(auto&r:results) if(seenrep.insert(r.rep).second) hist[r.pass]++;
  printf("pass histogram:"); for(auto&h:hist) printf(" %d:%d",h.first,h.second); printf("\n");
  if(getenv("FLOOD_DUMP")){ set<Q> sr; for(auto&r:results) if(r.pass>R && sr.insert(r.rep).second){ printf("D %d ",r.pass); pr(r.seed); printf(" "); pr(r.wit); printf("\n"); } }
  for(size_t i=0;i<results.size()&&i<8;i++){ auto&r=results[i];
    printf("pass %d seed ",r.pass); pr(r.seed); printf(" wit "); pr(r.wit); printf(" nodes %ld nlow %d%s\n",r.nodes,r.nlow,r.trunc?" TRUNC":""); }
}
