// t528u route A: degree-D Macaulay (Nullstellensatz) solve mod p, sparse Gaussian elimination with tracking.
// argv[1] = facts K: no tracking; on NONE also print every pivot row whose leading monomial has degree <= K (t529u staging).
// argv[1] = factstrack K (t532u): as facts K but with tracking; after each fact a line "TR n i e_0..e_{nv-1} c ..." (its cofactors).
// argv[1] = notrack: membership only (prints FOUND / NONE, no cofactors).
// Input (stdin): p nv D ng, then per generator: deg nterms, then nterms lines "e_0 .. e_{nv-1} c" (c already mod p).
// Rows = shifted generators m*g_i (deg m <= D - deg g_i), processed by increasing degree of m*g_i, then (i, m).
// Columns = monomials of degree <= D, larger degree = eliminated first, constant last.
// Output (stdout): "NONE" or "CERT k" followed by k lines "i e_0..e_{nv-1} c" (cofactor coefficient of m*g_i),
// plus "PIVHASH h" (fingerprint of the pivot structure, for prime-consistency checks). Deterministic.
#include <bits/stdc++.h>
using namespace std;
typedef uint64_t u64; typedef uint32_t u32;
static u64 P;
static u64 pw(u64 a, u64 e){u64 r=1;a%=P;while(e){if(e&1)r=(__uint128_t)r*a%P;a=(__uint128_t)a*a%P;e>>=1;}return r;}
int nv, D;
// monomial as multiset of var indices, packed key: degree in top bits then indices 6 bits each
static u64 key(const vector<int>& m){ u64 k=m.size(); for(int x: m) k=k*64+x; for(size_t t=m.size(); t<(size_t)D; t++) k=k*64; return k; }
int main(int argc, char** argv){
  bool track = !(argc > 1 && (string(argv[1]) == "notrack" || string(argv[1]) == "facts"));
  int factsK = (argc > 2 && (string(argv[1]) == "facts" || string(argv[1]) == "factstrack")) ? atoi(argv[2]) : -1;  // t529u staged mode: dump pivots of degree <= K  // t528u D=5: membership-only mode (no cofactors)
  int ng; if(scanf("%lu %d %d %d",&P,&nv,&D,&ng)!=4) return 1;
  vector<int> gdeg(ng); vector<vector<pair<vector<int>,u64>>> G(ng);
  for(int i=0;i<ng;i++){ int nt; scanf("%d %d",&gdeg[i],&nt); for(int t=0;t<nt;t++){ vector<int> m; for(int v=0;v<nv;v++){int e; scanf("%d",&e); while(e--) m.push_back(v);} u64 c; scanf("%lu",&c); G[i].push_back({m,c%P}); } }
  // all monomials of degree <= D, ordered: degree descending first gets HIGHER index
  vector<vector<int>> mons; {
    function<void(vector<int>&,int,int)> rec=[&](vector<int>& cur,int start,int left){ mons.push_back(cur); if(!left) return; for(int v=start; v<nv; v++){cur.push_back(v); rec(cur,v,left-1); cur.pop_back();} };
    vector<int> c; rec(c,0,D); }
  sort(mons.begin(),mons.end(),[](const vector<int>&a,const vector<int>&b){ if(a.size()!=b.size()) return a.size()<b.size(); return a>b; });
  int NR=mons.size(); unordered_map<u64,int> idx; idx.reserve(NR*2); for(int r=0;r<NR;r++) idx[key(mons[r])]=r;
  // shifted generators
  struct Col{int i; int m;}; vector<Col> cols; vector<int> cdeg;
  for(int i=0;i<ng;i++) for(int r=0;r<NR;r++) if((int)mons[r].size()<=D-gdeg[i]){ cols.push_back({i,r}); cdeg.push_back(gdeg[i]+mons[r].size()); }
  int NC=cols.size(); vector<int> order(NC); iota(order.begin(),order.end(),0);
  stable_sort(order.begin(),order.end(),[&](int a,int b){return cdeg[a]<cdeg[b];});
  fprintf(stderr,"rows(monomials) %d cols(shifts) %d\n",NR,NC);
  vector<int> pivOf(NR,-1); vector<vector<pair<u32,u32>>> Prow, Ptr; // pivot rows: poly (desc idx, lead coeff 1), track
  vector<u64> acc(NR,0), tacc(NC,0); vector<int> ttouch; vector<char> tmark(NC,0);
  u64 h=1469598103934665603ULL; size_t mem=0; long nred=0;
  for(int oi=0; oi<NC; oi++){
    int j=order[oi]; const Col& c=cols[j];
    int top=-1;
    for(auto& t: G[c.i]){ vector<int> m(t.first); m.insert(m.end(),mons[c.m].begin(),mons[c.m].end()); sort(m.begin(),m.end()); int r=idx.at(key(m)); acc[r]=(acc[r]+t.second)%P; top=max(top,r); }
    tacc[j]=1; tmark[j]=1; ttouch.push_back(j);
    int r=top;
    while(r>=0){
      while(r>=0 && acc[r]==0) r--;
      if(r<0) break;
      int pv=pivOf[r]; if(pv<0) break;
      u64 f=acc[r]; nred++;
      for(auto& e: Prow[pv]) acc[e.first]=(acc[e.first]+(P-f)*e.second)%P;
      if(track) for(auto& e: Ptr[pv]){ if(!tmark[e.first]){tmark[e.first]=1; ttouch.push_back(e.first);} tacc[e.first]=(tacc[e.first]+(P-f)*e.second)%P; }
    }
    if(r>=0){
      u64 inv=pw(acc[r],P-2);
      vector<pair<u32,u32>> pr, tr;
      for(int k=r;k>=0;k--) if(acc[k]){ pr.push_back({(u32)k,(u32)((__uint128_t)acc[k]*inv%P)}); acc[k]=0; }
      sort(ttouch.begin(),ttouch.end());
      for(int k: ttouch){ if(tacc[k]) tr.push_back({(u32)k,(u32)((__uint128_t)tacc[k]*inv%P)}); tacc[k]=0; tmark[k]=0; }
      ttouch.clear();
      h=(h^(u64)r^((u64)j<<20))*1099511628211ULL;
      mem+=(pr.size()+tr.size())*8;
      if(r==0){ // constant row: certificate
        if(!track){ printf("FOUND\nPIVHASH %lu pivots %zu reductions %ld processed %d mem %zu\n",h,Prow.size(),nred,oi+1,mem); return 0; }
        printf("CERT %zu\n",tr.size());
        for(auto& e: tr){ const Col& cc=cols[e.first]; vector<int> ex(nv,0); for(int v: mons[cc.m]) ex[v]++; printf("%d",cc.i); for(int v=0;v<nv;v++) printf(" %d",ex[v]); printf(" %u\n",e.second); }
        printf("PIVHASH %lu pivots %zu reductions %ld processed %d mem %zu\n",h,Prow.size(),nred,oi+1,mem);
        return 0; }
      pivOf[r]=Prow.size(); Prow.push_back(move(pr)); Ptr.push_back(move(tr));
    } else { for(int k: ttouch){ tacc[k]=0; tmark[k]=0; } ttouch.clear(); }
    if((oi&1023)==0) fprintf(stderr,"%d/%d pivots %zu mem %zu MB red %ld\n",oi,NC,Prow.size(),mem>>20,nred);
  }
  printf("NONE pivots %zu\n",Prow.size());
  if(factsK>=0){ size_t n=0; for(auto& pr: Prow) if((int)mons[pr[0].first].size()<=factsK) n++;
    printf("FACTS %zu\n",n);
    for(size_t q=0;q<Prow.size();q++){ auto& pr=Prow[q]; if((int)mons[pr[0].first].size()<=factsK){ printf("%zu",pr.size()); for(auto& e: pr){ vector<int> ex(nv,0); for(int v: mons[e.first]) ex[v]++; for(int v=0;v<nv;v++) printf(" %d",ex[v]); printf(" %u",e.second);} printf("\n");
      if(track){ printf("TR %zu",Ptr[q].size()); for(auto& e: Ptr[q]){ const Col& cc=cols[e.first]; vector<int> ex(nv,0); for(int v: mons[cc.m]) ex[v]++; printf(" %d",cc.i); for(int v=0;v<nv;v++) printf(" %d",ex[v]); printf(" %u",e.second);} printf("\n"); } } } }
  return 0;
}
