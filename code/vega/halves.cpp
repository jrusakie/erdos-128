// all halves of a weighted class graph: S subset full + one fractional class. returns near-optimal ones.
#include <vector>
#include <algorithm>
#include <cmath>
#include <cstdint>
using namespace std;
extern "C" double halves(int n,const double*w,const double*W /*n*n edge masses*/,double tol,int cap,int*outS,int*outj,double*outth,double*outc,int*cnt,const unsigned char*allow /*optional 2^n*n mask or null*/){
  // Gray code enumeration: keep mass r and deg[k]=sum_{i in S} W[i][k]
  uint32_t S=0;double m=0,E=0;vector<double> d(n,0.0);struct H{double c;uint32_t S;int j;double th;};vector<H> L;double best=1e9;
  uint32_t T=1u<<n;
  for(uint32_t g=0;g<T;g++){
    if(g){int b=__builtin_ctz(g);if(S>>b&1){S^=1u<<b;m-=w[b];for(int k=0;k<n;k++)d[k]-=W[b*n+k];E-=d[b];}else{E+=d[b];S^=1u<<b;m+=w[b];for(int k=0;k<n;k++)d[k]+=W[b*n+k];}
      if((g&4095)==0){ // refresh to avoid drift
        m=0;E=0;for(int k=0;k<n;k++)d[k]=0;for(int i=0;i<n;i++)if(S>>i&1){m+=w[i];for(int k=0;k<n;k++)d[k]+=W[i*n+k];}for(int i=0;i<n;i++)if(S>>i&1)E+=d[i];E/=2;}}
    double r=0.5-m;if(r<-1e-12)continue;if(E>best+tol)continue;
    for(int j=0;j<n;j++)if(!(S>>j&1)&&w[j]>1e-12&&r<=w[j]+1e-12){if(allow&&!allow[(size_t)S*n+j])continue;double th=max(0.0,r)/w[j];double c=E+th*d[j];if(c<best+tol){L.push_back({c,S,j,th});if(c<best)best=c;}}
  }
  vector<H> M;for(auto&h:L)if(h.c<best+tol)M.push_back(h);sort(M.begin(),M.end(),[](const H&a,const H&b){return a.c<b.c;});int k=min<int>(cap,M.size());
  for(int i=0;i<k;i++){outS[i]=M[i].S;outj[i]=M[i].j;outth[i]=M[i].th;outc[i]=M[i].c;}*cnt=k;return best;}
