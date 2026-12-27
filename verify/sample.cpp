// The distribution of sqrt(n) - a(n) for large n (Section 8, Theorem 23 and Conjecture 26).
// By Corollary 17, a(n) = M(n) + 1, where
//   M(n) = max{ n mod c : c >= 2, c(c-1) <= n, floor(n/c) + 1 is prime }   (max of {} = 0),
// whenever n - M(n) <= 2(M(n)+1)(M(n)+2).  The program checks this condition for every n it uses and fails otherwise.
//   ./sample JMIN JMAX COUNT SEED
// For j = JMIN, JMIN+2, ..., JMAX it draws COUNT integers n from [2^j, 2^(j+1)) (with replacement, by mt19937_64 seeded
// with SEED) and prints, for x in XS:
//   below  = #{n : sqrt(n) - a(n) < x n^(1/4) sqrt(log n)}          (the empirical distribution function at x),
//   sumN   = the sum of N_D(n) for D = ceil(x n^(1/4) sqrt(log n)) (the first moment in the proof of Theorem 23),
// and the mean of X_n = (sqrt(n) - a(n))/(n^(1/4) sqrt(log n)).  Here N_D(n) is the number of primes p > sqrt(m),
// m = n - k + 1, k = floor(sqrt n) - D, with n < cp <= n + c - k for some c; it is computed from the c in (k, sqrt(n)+2].
// Also checks the formula for a(n) against the definition (7.1) for all n <= 3000 to which it applies.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
using namespace std; typedef long long ll; typedef unsigned long long ull;
static vector<char> comp;   // comp[x]: x is not a prime
static ll isqrt(ll x){ ll r=(ll)sqrtl((long double)x); while(r*r>x) r--; while((r+1)*(r+1)<=x) r++; return r; }
static int fails=0;
static void fail(const char* msg, ll a, ll b){ printf("CHECK FAILED: %s (%lld, %lld)\n", msg, a, b); fails++; if(fails>20) exit(1); }
// M(n): the c are tested downwards from the largest c with c(c-1) <= n, until c - 1 <= M (as n mod c < c).
static ll Mof(ll n){ ll c=(1+isqrt(4*n+1))/2, best=0;
  if(c*(c-1)>n || (c+1)*c<=n){ printf("CHECK FAILED: largest c (%lld, %lld)\n", n, c); exit(1); }
  for(;c>=2 && c-1>best;c--){ ll r=n%c; if(r<=best) continue; ll q=n/c+1;
    if(q>=(ll)comp.size()){ printf("CHECK FAILED: prime table too small (%lld, %lld)\n", n, c); exit(1); }
    if(!comp[q]) best=r; }
  return best; }
static ll sd(ll n, ll p){ ll t=0; while(n){ t+=n%p; n/=p; } return t; }
static bool okDef(ll n, ll k){ if(k>n) return true; ll m=n-k+1;          // (7.1)
  for(ll p=2;p<=m+1;p++){ if(comp[p] || sd(m,p)<p) continue; bool d=false; for(ll i=0;i<k;i++) if((m+i)%p==0){ d=true; break; }
    if(!d) return false; }
  return true; }
static const int NX=6; static const double XS[NX]={0.25,0.5,0.75,1.0,1.5,2.0};
int main(int argc,char**argv){
  if(argc!=5){ fprintf(stderr,"usage: sample JMIN JMAX COUNT SEED\n"); return 2; }
  int jmin=atoi(argv[1]), jmax=atoi(argv[2]); ll count=atoll(argv[3]); ull seed=strtoull(argv[4],0,10);
  if(jmin<12 || jmax>40 || jmin>jmax || count<1){ fprintf(stderr,"bad arguments\n"); return 2; }
  ll P=3*isqrt(2LL<<jmax)+1000; comp.assign(P+1,0); comp[0]=comp[1]=1;
  for(ll i=2;i*i<=P;i++) if(!comp[i]) for(ll j=i*i;j<=P;j+=i) comp[j]=1;
  ll applies=0;
  for(ll n=1;n<=3000;n++){ ll M=Mof(n); if(n-M>2*(M+1)*(M+2)) continue; applies++;
    ll k=1; while(!okDef(n,k)) k++; if(k!=M+1) fail("a(n) != M(n)+1", n, k); }
  printf("a(n) = M(n) + 1 agrees with (7.1) for the %lld values n <= 3000 with n - M(n) <= 2(M(n)+1)(M(n)+2)\n", applies);
  mt19937_64 rng(seed);
  for(int j=jmin;j<=jmax;j+=2){
    ll lo=1LL<<j, len=1LL<<j; vector<ll> below(NX,0), sumN(NX,0); double sumX=0;
    for(ll t=0;t<count;t++){
      ll n=lo+(ll)(rng()%(ull)len), M=Mof(n);
      if(n-M>2*(M+1)*(M+2)){ fail("n - M(n) > 2(M(n)+1)(M(n)+2)", n, M); continue; }
      ll a=M+1, s=isqrt(n); double sq=sqrt((double)n), sc=sqrt(sq)*sqrt(log((double)n)), X=(sq-a)/sc; sumX+=X;
      for(int i=0;i<NX;i++){ if(X<XS[i]) below[i]++;
        ll D=(ll)ceil(XS[i]*sc), k=s-D, N=0;
        for(ll c=k+1;c<=s+2;c++){ ll r=n%c, q=n/c+1; if(r<k) continue;
          if(q>=(ll)comp.size()){ printf("CHECK FAILED: prime table too small (%lld, %lld)\n", n, c); exit(1); }
          if(!comp[q] && q*q>n-k+1) N++; }
        sumN[i]+=N; } }
    printf("j=%d: %lld values of n in [2^%d, 2^%d), mean X = %.4f\n", j, count, j, j+1, sumX/count);
    for(int i=0;i<NX;i++) printf("  x=%.2f below=%lld sumN=%lld\n", XS[i], below[i], sumN[i]);
    fflush(stdout); }
  if(fails){ printf("CHECK FAILED: %d failures\n", fails); return 1; }
  return 0;
}
