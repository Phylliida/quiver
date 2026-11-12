// Exhaustive test of Conjecture G in balls around the labelled acyclic set (C++ port of ball.py).
// usage: ballg n R nodelimit < seeds.txt   (one seed per line: upper-triangular entries, row-major, b_ij>0: i->j)
// For each seed: S = sink/source closure of the seed; BFS (non-forks only) to radius 2R; add closures of acyclic quivers
// found; repeat to fixpoint. Then distances <= R are exact. Check G at every non-fork node with 1<=d<=R:
// every neighbour at distance d-1 has M <= M(X).  Also S2 (some closer neighbour with M<=M(X)).
#include <bits/stdc++.h>
using namespace std;
typedef long long ll; typedef __int128 LL;
static int n, m;
static int P[8][8];            // pair index
struct Q { LL b[21]; bool operator==(const Q&o) const { return memcmp(b, o.b, sizeof(LL)*m)==0; } };
struct H { size_t operator()(const Q&q) const { size_t h=1469598103934665603ULL; for(int i=0;i<m;i++){ h^=(size_t)(unsigned long long)q.b[i]+(size_t)(unsigned long long)(q.b[i]>>64)*31+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2);} return h; } };
inline LL A(const Q&q,int i,int j){ if(i==j) return 0; return i<j? q.b[P[i][j]] : -q.b[P[j][i]]; }
const LL LIM = ((LL)1)<<124;
bool mutate(const Q&q,int k,Q&r){
  r=q;
  for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){
    int p=P[i][j];
    if(i==k||j==k){ r.b[p]=-q.b[p]; continue; }
    LL a=A(q,i,k), c=A(q,k,j);
    if((a>0&&c>0)||(a<0&&c<0)){ LL pr; if(__builtin_mul_overflow(a<0?-a:a, c<0?-c:c, &pr)) return false;
      LL v = a>0 ? q.b[p]+pr : q.b[p]-pr; if(v>LIM||v<-LIM) return false; r.b[p]=v; }
  }
  return true;
}
LL Mx(const Q&q){ LL x=0; for(int i=0;i<m;i++) x=max(x, q.b[i]<0?-q.b[i]:q.b[i]); return x; }
bool acyc_on(const Q&q, const vector<int>&V){
  int s=V.size(); vector<int> indeg(s,0); for(int a=0;a<s;a++) for(int c=0;c<s;c++) if(A(q,V[a],V[c])>0) indeg[c]++;
  vector<int> st; for(int a=0;a<s;a++) if(!indeg[a]) st.push_back(a); int seen=0;
  while(!st.empty()){ int a=st.back(); st.pop_back(); seen++; for(int c=0;c<s;c++) if(A(q,V[a],V[c])>0){ if(--indeg[c]==0) st.push_back(c);} }
  return seen==s;
}
bool acyclic(const Q&q){ vector<int> V(n); iota(V.begin(),V.end(),0); return acyc_on(q,V); }
bool isfork(const Q&q){
  for(int i=0;i<m;i++) if(q.b[i]<2&&q.b[i]>-2) return false;
  for(int r=0;r<n;r++){
    vector<int> in,out; for(int i=0;i<n;i++){ if(A(q,i,r)>0) in.push_back(i); if(A(q,r,i)>0) out.push_back(i);} 
    if(in.empty()||out.empty()) continue;
    bool ok=true;
    for(int i:in){ for(int j:out){ LL c=A(q,j,i); if(!(c>A(q,i,r)&&c>A(q,r,j))){ok=false;break;} } if(!ok)break; }
    if(ok && acyc_on(q,in) && acyc_on(q,out)) return true;
  }
  return false;
}
bool sinksource(const Q&q,int k){ bool pos=true,neg=true; for(int j=0;j<n;j++){ LL a=A(q,k,j); if(a<0) pos=false; if(a>0) neg=false; } return pos||neg; }
void closure(const Q&q, unordered_set<Q,H>&S){
  vector<Q> st; if(S.insert(q).second) st.push_back(q);
  while(!st.empty()){ Q x=st.back(); st.pop_back(); for(int k=0;k<n;k++) if(sinksource(x,k)){ Q y; mutate(x,k,y); if(S.insert(y).second) st.push_back(y);} }
}
int main(int argc,char**argv){
  n=atoi(argv[1]); int R=atoi(argv[2]); long limit=atol(argv[3]); m=n*(n-1)/2;
  int p=0; for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) P[i][j]=p++;
  string line; long totchecked=0, totviol=0, tots2=0, totaway=0, totg2=0, totsk=0, totsk1=0, totsk2=0; long nseeds=0;
  while(getline(cin,line)){
    for(char&c:line) if(c=='['||c==']'||c==','||c=='('||c==')') c=' ';
    stringstream ss(line); Q q; memset(q.b,0,sizeof q.b); int cnt=0; long long v; while(ss>>v){ if(cnt<m) q.b[cnt]=v; cnt++; }
    if(cnt!=m) continue;
    nseeds++;
    unordered_set<Q,H> S; closure(q,S);
    unordered_map<Q,int,H> dist; int Rok=2*R; bool trunc=false, ovf=false; int rounds=0; int ovfd=1000;
    while(true){
      rounds++; dist.clear(); vector<Q> layer; ovfd=1000;
      for(auto&x:S){ dist[x]=0; layer.push_back(x); }
      int d=0; trunc=false;
      while(d<2*R && !layer.empty()){
        vector<Q> nxt;
        for(auto&x:layer) for(int k=0;k<n;k++){ Q y; if(!mutate(x,k,y)){ ovf=true; ovfd=min(ovfd,d+1); continue; } if(dist.count(y)) continue; if(isfork(y)) continue; dist[y]=d+1; nxt.push_back(y); }
        d++; layer.swap(nxt);
        if((long)dist.size()>limit){ trunc=true; break; }
      }
      Rok = trunc? d-1 : 2*R; Rok=min(Rok, ovfd-1);  // BFS exact below first overflow depth
      vector<Q> nw; for(auto&kv:dist) if(kv.second>0 && acyclic(kv.first)) nw.push_back(kv.first);
      if(nw.empty()) break;
      for(auto&x:nw) closure(x,S);
    }
    int Rdone = min(R, Rok/2);
    long checked=0, viol=0, s2=0, awaychk=0, g2viol=0, skchk=0, sk1viol=0, sk2viol=0, unknownK=0; vector<string> ex;
    for(auto&kv:dist){
      int dx=kv.second; if(dx==0||dx>Rdone) continue; const Q&x=kv.first; checked++;
      LL mx=Mx(x); bool anyle=false, bad=false;
      for(int k=0;k<n;k++){ Q y; if(!mutate(x,k,y)) continue; auto it=dist.find(y); if(it!=dist.end() && it->second==dx-1){ LL my=Mx(y); if(my<=mx) anyle=true; else bad=true; } }
      if(bad){ viol++; if(ex.size()<3){ string s="("; for(int i=0;i<m;i++){ s+=to_string((long double)x.b[i]); s+= (i+1<m?",":")"); } s+=" d="+to_string(dx); ex.push_back(s);} }
      if(!anyle) s2++;
      if(dx+1<=Rdone){  // SK: away set spans an acyclic subquiver; max-restricted opposite-edge condition
        vector<int> away, inK(n,0);
        for(int k=0;k<n;k++){ Q y; bool okm=mutate(x,k,y); auto it= okm? dist.find(y) : dist.end(); if(it!=dist.end() && it->second==dx+1) away.push_back(k); else if(it!=dist.end() && it->second<=dx) inK[k]=1; else if(okm && isfork(y)) away.push_back(k); else unknownK++; }
        skchk++;
        if(!acyc_on(x,away)){ sk1viol++; if(ex.size()<8){ string s="SK1 ("; for(int i=0;i<m;i++){ s+=to_string((long double)x.b[i]); s+=(i+1<m?",":")"); } s+=" d="+to_string(dx); ex.push_back(s);} }
        for(int k=0;k<n;k++) if(inK[k]) for(int q=0;q<n;q++) for(int j:away){ if(q==k||q==j||j==k) continue;
          LL a=A(x,k,q), b=A(x,q,j), c=A(x,j,k); bool cyc=(a>0&&b>0&&c>0)||(a<0&&b<0&&c<0); if(!cyc) continue;
          LL aa=a<0?-a:a, bb=b<0?-b:b; if(aa==mx && bb<mx){ sk2viol++; if(ex.size()<8){ string s="SK2 ("; for(int i=0;i<m;i++){ s+=to_string((long double)x.b[i]); s+=(i+1<m?",":")"); } s+=" d="+to_string(dx); ex.push_back(s);} } }
      }
      if(dx+1<=Rdone){  // G'': every away move leaves some maximal entry of x undecreased
        for(int k=0;k<n;k++){ Q y; if(!mutate(x,k,y)) continue; auto it=dist.find(y); if(it==dist.end()||it->second!=dx+1) continue;
          awaychk++; bool surv=false; for(int i=0;i<m;i++){ LL a=x.b[i]<0?-x.b[i]:x.b[i]; LL c=y.b[i]<0?-y.b[i]:y.b[i]; if(a==mx && c>=mx){ surv=true; break; } }
          if(!surv){ g2viol++; if(ex.size()<6){ string s="G2 ("; for(int i=0;i<m;i++){ s+=to_string((long double)x.b[i]); s+=(i+1<m?",":")"); } s+=" k="+to_string(k)+" d="+to_string(dx); ex.push_back(s);} } }
      }
    }
    totchecked+=checked; totviol+=viol; tots2+=s2;
    printf("seed "); for(int i=0;i<m;i++) printf("%lld ", (long long)q.b[i]);
    printf("| nacyc %zu nodes %zu rounds %d Rdone %d checked %ld viol %ld s2fail %ld away %ld g2viol %ld sk %ld sk1 %ld sk2 %ld unk %ld ovfd %d\n", S.size(), dist.size(), rounds, Rdone, checked, viol, s2, awaychk, g2viol, skchk, sk1viol, sk2viol, unknownK, ovfd); totaway+=awaychk; totg2+=g2viol; totsk+=skchk; totsk1+=sk1viol; totsk2+=sk2viol;
    for(auto&s:ex) printf("  VIOL %s\n", s.c_str());
    fflush(stdout);
  }
  printf("TOTAL seeds %ld checked %ld viol %ld s2fail %ld away %ld g2viol %ld sk %ld sk1 %ld sk2 %ld\n", nseeds, totchecked, totviol, tots2, totaway, totg2, totsk, totsk1, totsk2);
}
