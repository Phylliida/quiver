// Random-walk test of Conjecture G (C++ port of gen_walk.py + geo.py, checking G at every node on geodesics).
// usage: geog n R pzero Lmin Lmax count rngseed nodelimit
// Input generation: random acyclic seed (random linear order, entries in [0,R], each zero with prob pzero), connected,
// random non-backtracking walk of length L in [Lmin,Lmax], then unfork (follow points of return) to a non-fork root X.
// BFS from X through non-forks to the first layer D containing an acyclic quiver; good = nodes on geodesics.
// At every good node Y (d(Y) = D - dist(Y)): every closer neighbour (good, next layer) must have M <= M(Y).
#include <bits/stdc++.h>
using namespace std;
typedef long long ll; typedef __int128 LL;
static int n, m; static int P[8][8];
struct Q { LL b[21]; bool operator==(const Q&o) const { return memcmp(b,o.b,sizeof(LL)*m)==0; } };
struct H { size_t operator()(const Q&q) const { size_t h=1469598103934665603ULL; for(int i=0;i<m;i++){ h^=(size_t)(unsigned long long)q.b[i]+(size_t)(unsigned long long)(q.b[i]>>64)*31+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2);} return h; } };
inline LL A(const Q&q,int i,int j){ if(i==j) return 0; return i<j? q.b[P[i][j]] : -q.b[P[j][i]]; }
const LL LIM=((LL)1)<<124;
bool mutate(const Q&q,int k,Q&r){ r=q; for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){ int p=P[i][j]; if(i==k||j==k){ r.b[p]=-q.b[p]; continue; }
  LL a=A(q,i,k), c=A(q,k,j); if((a>0&&c>0)||(a<0&&c<0)){ LL pr; if(__builtin_mul_overflow(a<0?-a:a,c<0?-c:c,&pr)) return false; LL v=a>0? q.b[p]+pr : q.b[p]-pr; if(v>LIM||v<-LIM) return false; r.b[p]=v; } } return true; }
LL Mx(const Q&q){ LL x=0; for(int i=0;i<m;i++){ LL v=q.b[i]<0?-q.b[i]:q.b[i]; if(v>x) x=v; } return x; }
bool acyc_on(const Q&q,const vector<int>&V){ int s=V.size(); vector<int> indeg(s,0); for(int a=0;a<s;a++) for(int c=0;c<s;c++) if(A(q,V[a],V[c])>0) indeg[c]++;
  vector<int> st; for(int a=0;a<s;a++) if(!indeg[a]) st.push_back(a); int seen=0; while(!st.empty()){ int a=st.back(); st.pop_back(); seen++; for(int c=0;c<s;c++) if(A(q,V[a],V[c])>0){ if(--indeg[c]==0) st.push_back(c);} } return seen==s; }
bool acyclic(const Q&q){ vector<int> V(n); iota(V.begin(),V.end(),0); return acyc_on(q,V); }
int por(const Q&q){ for(int i=0;i<m;i++) if(q.b[i]<2&&q.b[i]>-2) return -1;
  for(int r=0;r<n;r++){ vector<int> in,out; for(int i=0;i<n;i++){ if(A(q,i,r)>0) in.push_back(i); if(A(q,r,i)>0) out.push_back(i);} if(in.empty()||out.empty()) continue;
    bool ok=true; for(int i:in){ for(int j:out){ LL c=A(q,j,i); if(!(c>A(q,i,r)&&c>A(q,r,j))){ok=false;break;} } if(!ok)break; }
    if(ok&&acyc_on(q,in)&&acyc_on(q,out)) return r; } return -1; }
bool connected(const Q&q){ vector<int> seen(n,0); seen[0]=1; vector<int> st={0}; int c=1; while(!st.empty()){ int v=st.back(); st.pop_back(); for(int w=0;w<n;w++) if(!seen[w]&&A(q,v,w)!=0){ seen[w]=1; c++; st.push_back(w);} } return c==n; }
string str(const Q&q){ string s="("; for(int i=0;i<m;i++){ char buf[64]; snprintf(buf,64,"%.6Lg",(long double)q.b[i]); s+=buf; s+=(i+1<m?",":")"); } return s; }
int main(int argc,char**argv){
  n=atoi(argv[1]); int R=atoi(argv[2]); double pz=atof(argv[3]); int Lmin=atoi(argv[4]), Lmax=atoi(argv[5]); long count=atol(argv[6]); unsigned seed=atoi(argv[7]); long limit=atol(argv[8]);
  m=n*(n-1)/2; int p=0; for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) P[i][j]=p++;
  mt19937_64 rng(seed);
  vector<Q> seedlist;
  if(argc>9){ ifstream in(argv[9]); string line; while(getline(in,line)){ for(char&c:line) if(c=='['||c==']'||c==',') c=' '; stringstream ss(line); Q q; memset(q.b,0,sizeof q.b); int cnt=0; long long v; while(ss>>v){ if(cnt<m) q.b[cnt]=v; cnt++; } if(cnt==m) seedlist.push_back(q); } }
  long done=0, capped=0, nodesChecked=0, viol=0, ovfskip=0; map<int,long> Dh;
  unordered_set<Q,H> inputs;
  long tries=0;
  while(done+capped<count && tries<100*count){
    tries++;
    vector<int> perm(n); iota(perm.begin(),perm.end(),0); shuffle(perm.begin(),perm.end(),rng); vector<int> pos(n); for(int i=0;i<n;i++) pos[perm[i]]=i;
    Q q; memset(q.b,0,sizeof q.b);
    if(!seedlist.empty()){ q=seedlist[rng()%seedlist.size()]; }
    else for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){ int w = (uniform_real_distribution<double>(0,1)(rng)<pz)?0:(int)(rng()%(R+1)); q.b[P[i][j]] = pos[i]<pos[j]? w : -w; }
    if(!connected(q)) continue;
    int L=Lmin+(int)(rng()%(Lmax-Lmin+1)); int last=-1; bool ok=true;
    for(int s=0;s<L;s++){ int k; do{ k=rng()%n; }while(k==last); Q r; if(!mutate(q,k,r)){ ok=false; break; } q=r; last=k; }
    if(!ok){ ovfskip++; continue; }
    int r=por(q); int guard=0; bool center=false;
    while(r>=0 && guard<100000){ Q y; if(!mutate(q,r,y)){ ok=false; break; } int r2=por(y); if(r2==r){ center=true; break; } q=y; r=r2; guard++; }
    if(!ok||center||r>=0){ ovfskip++; continue; }
    if(acyclic(q) || inputs.count(q)) continue;
    inputs.insert(q);
    // BFS
    unordered_map<Q,int,H> dist; vector<vector<Q>> layers; layers.push_back({q}); dist[q]=0; bool capd=false, ovf=false;
    while(true){
      bool hit=false; for(auto&x:layers.back()) if(acyclic(x)){ hit=true; break; }
      if(hit) break;
      vector<Q> nxt; int d=layers.size();
      for(auto&x:layers.back()) for(int k=0;k<n;k++){ Q y; if(!mutate(x,k,y)){ ovf=true; continue; } if(dist.count(y)) continue; if(por(y)>=0) continue; dist[y]=d; nxt.push_back(y); }
      if(nxt.empty()){ capd=true; break; }
      layers.push_back(nxt);
      if((long)dist.size()>limit){ capd=true; break; }
    }
    if(capd||ovf){ capped++; continue; }
    int D=layers.size()-1; Dh[D]++; done++;
    if(done%50==0){ printf("progress done %ld capped %ld goodnodes %ld viol %ld maxD %d\n", done, capped, nodesChecked, viol, Dh.rbegin()->first); fflush(stdout); }
    unordered_set<Q,H> good; for(auto&x:layers[D]) if(acyclic(x)) good.insert(x);
    for(int d=D-1; d>=0; d--) for(auto&x:layers[d]){ for(int k=0;k<n;k++){ Q y; mutate(x,k,y); auto it=dist.find(y); if(it!=dist.end()&&it->second==d+1&&good.count(y)){ good.insert(x); break; } } }
    for(int d=0; d<D; d++) for(auto&x:layers[d]){ if(!good.count(x)) continue; nodesChecked++; LL mx=Mx(x);
      for(int k=0;k<n;k++){ Q y; mutate(x,k,y); auto it=dist.find(y); if(it!=dist.end()&&it->second==d+1&&good.count(y)&&Mx(y)>mx){ viol++; if(viol<=10) printf("VIOL input %s node %s d=%d k=%d\n", str(q).c_str(), str(x).c_str(), D-d, k); } } }
  }
  printf("n %d R %d pz %.2f L %d-%d done %ld capped %ld ovfskip %ld goodnodes %ld viol %ld\nDhist", n,R,pz,Lmin,Lmax,done,capped,ovfskip,nodesChecked,viol);
  for(auto&kv:Dh) printf(" %d:%ld",kv.first,kv.second); printf("\n");
}
