// The integral index a(n) = min{ k >= 1 : B_n^{(k)}(x) in Z[x] }  (OEIS A366189), from Proposition 9:
//   a(n) <= k  <=>  k > n, or every prime p with s_p(m) >= p, m = n-k+1, divides m(m+1)...(m+k-1).
// A prime p <= k always divides the product, and a prime p > m/k never violates the condition (see the proof of
// Theorem 10), so only the primes in (k, m/k] are tested.  The condition is monotone in k (S_k is contained in
// S_{k+1}), so a(n) is found by bisection.  For n <= 3000 a(n) is recomputed without these two shortcuts.
//   ./index N      checks, for n <= N:
//     Theorem 10    for every k with (k+1)p_k - 1 <= N (p_k the least prime > k): the least n with a(n) > k is
//                   (k+1)p_k - 1;
//     Corollary 11  a(n) <= ceil(sqrt(n+2)) - 1, with equality for n = p^2 - 1; the least n with a(n) = k is kq - 1
//                   (q the least prime >= k); S_k contains 1, ..., k^2+2k-1, and k^2+2k iff k+1 is not a prime;
//     the 86 terms of A366189 listed in the OEIS;
//     Lemmas 14, 15  exhaustively for m <= 2000, all k and all primes p;
//     Theorem 16    for n <= 20000 (n <= 1000 without the bound on c) and all k with m <= 2k(k+1), and for all n <= N at k = a(n) and k = a(n) - 1;
//     Corollary 17  a(n) >= M(n) + 1 for all n <= N, with equality whenever n - M(n) <= 2(M(n)+1)(M(n)+2), where
//                   M(n) = max{n mod c : c >= 2, c(c-1) <= n, floor(n/c)+1 prime};
//     Corollary 18  a(AB-1) >= A for every prime B and 1 <= A <= B with AB - 1 <= N, and a(n) = ceil(sqrt(n+2)) - 1
//                   iff n+1 or n+2 is the square of a prime p, or n+1 = p(p-1) or p(p-2);
//     Theorem 19    for every n = t^2 - d^2 - 1 <= N with d >= 2, t >= 3d^2;
//     Theorem 25    a(n) > floor(sqrt n) - D iff n = p(p-delta) - t (p prime, delta >= 0, t >= 1, t + ceil(delta/2) <= D+1),
//                   for D <= 62 and ((D+1)(D+3))^2 <= n <= N, and for D <= 1 and all n <= N;
//     Lemma 21      a(t^2) = t - D*(t) for every t with t^2 <= N to which it applies;
//   and prints, for k <= 24, |S_k|, max S_k and #{n : a(n) = k} (these equal the values for all n once N > max S_24),
//   min a(n)/sqrt(n) and max (sqrt(n) - a(n))/(n^(1/4) log n) over the dyadic blocks [2^j, 2^(j+1)) contained in [1, N],
//   the records of D*(t)/sqrt(t log t), and the distribution of (sqrt(n) - a(n))/(n^(1/4) sqrt(log n)) on the last
//   dyadic block (Conjecture 26).
// Exits with status 1 if a check fails.  Integer arithmetic only.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <cmath>
using namespace std; typedef long long ll;
static vector<int> pr; static vector<char> comp;   // comp[x]: x is not a prime (x >= 2)
static ll isqrt(ll x){ ll lo=0, hi=3037000499LL; while(lo<hi){ ll mid=lo+(hi-lo+1)/2; if(mid<=x/mid) lo=mid; else hi=mid-1; } return lo; }
static inline ll sd(ll n, ll p){ ll t=0; while(n){ t+=n%p; n/=p; } return t; }
static int fails=0;
static void fail(const char* msg, ll a, ll b){ printf("CHECK FAILED: %s (%lld, %lld)\n", msg, a, b); fails++; if(fails>20) exit(1); }
// a(n) <= k ?
static bool ok(ll n, ll k){
  if(k>n) return true;
  ll m=n-k+1, hi=m/k;
  for(size_t i=upper_bound(pr.begin(),pr.end(),(int)k)-pr.begin(); i<pr.size() && pr[i]<=hi; i++){
    ll p=pr[i]; if((p-m%p)%p>=k && sd(m,p)>=p) return false; }
  return true; }
// the same without shortcuts: all primes p <= m, and the product m(m+1)...(m+k-1) tested directly
static bool okSlow(ll n, ll k){
  if(k>n) return true;
  ll m=n-k+1;
  for(size_t i=0;i<pr.size() && pr[i]<=m;i++){ ll p=pr[i]; if(sd(m,p)<p) continue;
    bool div=false; for(ll j=0;j<k;j++) if((m+j)%p==0){ div=true; break; }
    if(!div) return false; }
  return true; }
// Theorem 16: for 1 <= k <= n with m = n-k+1 <= 2k(k+1), n is in S_k iff there are no integer c and prime
// p > sqrt(m) with n < cp <= n+c-k.  Such c satisfy k < c <= (m-1)/s, s = floor(sqrt m); with slow, all c <= n are tried.
static bool okD(ll n, ll k, bool slow=false){
  ll m=n-k+1, s=isqrt(m), cmax= slow? n : (m-1)/s;
  for(ll c=k+1;c<=cmax;c++){ ll p=n/c+1;                    // the least p with cp > n
    if(c*p<=n+c-k && p*p>m && !comp[p]) return false; }
  return true; }
static bool isPrime(ll x){ if(x<2) return false; for(ll d=2;d*d<=x;d++) if(x%d==0) return false; return true; }
// Lemmas 14 and 15 for m <= 2000: p is a witness for (m,k), i.e. s_p(m) >= p and p divides none of m, ..., m+k-1,
// iff s_p(m) >= p and k <= j, j = (p - m mod p) mod p the least j >= 0 with p | m+j.
static void lemmas(){
  ll cntA=0, cntB=0;
  for(ll m=1;m<=2000;m++) for(ll p=2;p<=m+1;p++){ if(!isPrime(p)) continue;
    bool good=sd(m,p)>=p; ll j=(p-m%p)%p;
    if(p*p<=m){ if(good && j>=1){ cntA++; if(!(m>2*j*(j+1))) fail("Lemma 14", m, p); } }
    else for(ll k=1;k<=m;k++){ bool wit=good && k<=j;
      ll c=(m+k+p-1)/p; bool ex= c*p<m+c;        // cp < m+c, i.e. c(p-1) < m, holds for some c >= (m+k)/p iff for the least
      if(wit!=ex) fail("Lemma 15", m*10000+k, p);
      cntB++; } }
  printf("Lemmas 14 and 15: checked for all m <= 2000, all primes p <= m+1 and all k <= m (%lld and %lld cases)\n", cntA, cntB); }
static const int OEIS[86]={1,1,2,1,2,1,2,3,2,1,2,1,2,3,2,2,3,3,4,3,2,3,4,5,2,3,4,1,2,1,2,3,4,5,3,1,2,3,4,5,6,3,4,5,4,
  5,6,7,5,3,4,3,4,5,2,3,2,3,4,1,2,3,4,5,6,3,4,4,5,2,3,3,4,5,6,7,6,3,4,3,4,5,6,5,6,7};
int main(int argc,char**argv){
  if(argc!=2){ fprintf(stderr,"usage: index N\n"); return 2; }
  ll N=atoll(argv[1]); ll P=N+2*isqrt(N)+100;
  comp.assign(P+1,0); comp[0]=comp[1]=1;
  for(ll i=2;i<=P;i++) if(!comp[i]){ pr.push_back((int)i); for(ll j=i*i;j<=P;j+=i) comp[j]=1; }
  lemmas();
  vector<int> a(N+1,0);
  for(ll n=1;n<=N;n++){
    ll r=isqrt(n+2), ub=(r*r==n+2)? r-1 : r;                  // ceil(sqrt(n+2)) - 1
    if(!ok(n,ub)) fail("Corollary 11: a(n) > ceil(sqrt(n+2))-1", n, ub);
    ll lo=1, hi=ub; while(lo<hi){ ll mid=(lo+hi)/2; if(ok(n,mid)) hi=mid; else lo=mid+1; }
    a[n]=(int)lo;
    if(n<=3000){ ll k=1; while(!okSlow(n,k)) k++; if(k!=lo) fail("slow and fast computation differ", n, k); }
  }
  for(int i=0;i<86 && i<N;i++) if(a[i+1]!=OEIS[i]) fail("differs from the OEIS terms", i+1, a[i+1]);
  printf("a(n) for n <= %lld; the first 86 values agree with OEIS A366189; recomputed without shortcuts for n <= 3000\n", N);
  // Corollary 11, equality
  ll neq=0;
  for(int p: pr){ ll n=(ll)p*p-1; if(n>N) break; if(a[n]!=p) fail("a(p^2-1) != p", p, a[n]); neq++; }
  printf("Corollary 11: a(n) <= ceil(sqrt(n+2))-1 for all n <= %lld, and a(p^2-1) = p for the %lld primes p with p^2-1 <= %lld\n", N, neq, N);
  // Corollary 11: the least n with a(n) = k, and the initial interval of S_k
  { vector<ll> firstEq(N+2, 0); for(ll n=N;n>=1;n--) if(a[n]<=N) firstEq[a[n]]=n;
    ll K1=0, K2=0, pm=0, n=0;                                 // pm = max(a(1), ..., a(n))
    for(ll k=1;;k++){ ll q=*lower_bound(pr.begin(),pr.end(),(int)k); if(k*q-1>N) break;
      if(firstEq[k]!=k*q-1) fail("Corollary 11: least n with a(n) = k", k, firstEq[k]);
      K1=k; }
    for(ll k=1;k*k+2*k<=N;k++){ while(n<k*k+2*k-1){ n++; pm=max(pm,(ll)a[n]); }
      if(pm>k) fail("Corollary 11: S_k does not contain 1..k^2+2k-1", k, pm);
      if((a[k*k+2*k]<=k)!=(bool)comp[k+1]) fail("Corollary 11: k^2+2k in S_k iff k+1 is not prime", k, a[k*k+2*k]);
      K2=k; }
    printf("Corollary 11: the least n with a(n) = k is kq-1 for all k <= %lld; S_k contains 1, ..., k^2+2k-1, and k^2+2k iff k+1 is not a prime, for all k <= %lld\n", K1, K2); }
  // Theorem 10: first n with a(n) > k
  vector<ll> first; ll run=0;                                 // first[k] = least n with a(n) > k
  for(ll n=1;n<=N;n++) while(a[n]>run){ first.push_back(n); run++; }   // first[run] for run = 0, 1, ...
  ll K=0;
  for(ll k=1;;k++){
    ll p=*upper_bound(pr.begin(),pr.end(),(int)k); ll want=(k+1)*p-1;
    if(want>N) break;
    if(k>=(ll)first.size()) { fail("no n <= N with a(n) > k", k, want); break; }
    if(first[k]!=want) fail("Theorem 10: least n with a(n) > k", k, first[k]);
    K=k; }
  printf("Theorem 10: the least n with a(n) > k is (k+1)p_k - 1 for all k <= %lld\n", K);
  // Theorem 16
  { ll tests=0;
    for(ll n=1;n<=20000 && n<=N;n++) for(ll k=1;k<=n;k++){ ll m=n-k+1; if(m>2*k*(k+1)) continue;
      bool d=okD(n,k, n<=1000); if(d!=(k>=a[n])) fail("Theorem 16 (all k)", n, k); tests++; }
    for(ll n=1;n<=N;n++) for(ll k=a[n]-1;k<=a[n];k++){ if(k<1) continue; ll m=n-k+1; if(m>2*k*(k+1)) continue;
      if(okD(n,k)!=(k>=a[n])) fail("Theorem 16 (k = a(n), a(n)-1)", n, k);
      tests++; }
    printf("Theorem 16: agrees with (7.1) for all n <= 20000 (trying all c <= n for n <= 1000) and all k with m <= 2k(k+1), and for all n <= %lld at k = a(n), a(n)-1 (%lld tests)\n", N, tests); }
  // Corollary 18
  { ll tests=0;
    for(int B: pr){ if(B>N+1) break; for(ll A=1;A<=B && A*B-1<=N;A++){ tests++; if(a[A*B-1]<A) fail("Corollary 18", A, B); } }
    printf("Corollary 18: a(AB-1) >= A for all primes B and 1 <= A <= B with AB-1 <= %lld (%lld pairs)\n", N, tests); }
  // Corollary 18, second part: a(n) = ceil(sqrt(n+2)) - 1 iff n+1 or n+2 is the square of a prime p, or n+1 = p(p-1) or p(p-2)
  { ll cnt=0;
    for(ll n=1;n<=N;n++){ ll r=isqrt(n+2), ub=(r*r==n+2)? r-1 : r; bool mx=(a[n]==ub), f=false;
      ll t=isqrt(n+1); if(t*t==n+1 && !comp[t]) f=true;
      t=isqrt(n+2); if(t*t==n+2 && !comp[t]) f=true;
      for(ll p=isqrt(n+1); p<=isqrt(n+1)+3; p++) if(p>=2 && !comp[p] && (p*(p-1)==n+1 || p*(p-2)==n+1)) f=true;
      if(mx!=f) fail("Corollary 18: a(n) = ceil(sqrt(n+2))-1 iff n has one of the four forms", n, a[n]);
      if(mx) cnt++; }
    printf("Corollary 18: a(n) = ceil(sqrt(n+2))-1 iff n+1 or n+2 is the square of a prime p, or n+1 = p(p-1) or n+1 = p(p-2), for all n <= %lld (%lld such n)\n", N, cnt); }
  // Theorem 25: for n >= ((D+1)(D+3))^2, a(n) > floor(sqrt n) - D iff n = p(p-delta) - t with p prime, delta >= 0,
  // t >= 1, t + ceil(delta/2) <= D+1.  r[n] = min(t + ceil(delta/2)) over these representations (capped), and
  // a(n) > floor(sqrt n) - D iff g(n) = floor(sqrt n) + 1 - a(n) <= D.  Checked for D <= 62, and for D <= 1 for all n.
  { const int R=63; vector<unsigned char> r(N+1,255);
    for(size_t i=0;i<pr.size();i++){ ll p=pr[i]; if(p*(p-2*R)-R-1>N) break;
      for(ll d=0; d<=2*R && d<p; d++) for(ll t=1; t+(d+1)/2<=R+1; t++){ ll n=p*(p-d)-t;
        if(n>=1 && n<=N){ int v=(int)(t+(d+1)/2); if(v<r[n]) r[n]=(unsigned char)v; } } }
    const int DS[6]={0,1,2,5,10,20}; ll cnt[6]={0,0,0,0,0,0}, last35=-1, n35=(ll)(36*38)*(36*38);
    for(ll n=1;n<=N;n++){ ll s=isqrt(n), g=s+1-a[n], rv=r[n];
      if(g<0) fail("Theorem 25: a(n) > floor(sqrt n) + 1", n, a[n]);
      int Dm=1; while(Dm<62 && (ll)(Dm+2)*(Dm+4)*(ll)(Dm+2)*(Dm+4)<=n) Dm++;
      if(min(g,(ll)Dm+1)!=min(rv-1,(ll)Dm+1)) fail("Theorem 25: the characterization fails", n, g);
      for(int i=0;i<6;i++) if(g<=DS[i]) cnt[i]++;
      if(n<n35 && ((g<=35)!=(rv<=36))) last35=n; }
    ll ps=upper_bound(pr.begin(),pr.end(),(int)isqrt(N))-pr.begin();
    printf("Theorem 25: a(n) > floor(sqrt n) - D iff n = p(p-delta) - t with t >= 1, t + ceil(delta/2) <= D+1, for all D <= 62 "
           "and (D+1)^2(D+3)^2 <= n <= %lld, and for D <= 1 and all n <= %lld\n", N, N);
    printf("Theorem 25: #{n <= %lld : a(n) > floor(sqrt n) - D} for D = 0, 1, 2, 5, 10, 20:", N);
    for(int i=0;i<6;i++) printf(" %lld", cnt[i]);
    printf("; (D+1)^2 pi(sqrt N):"); for(int i=0;i<6;i++) printf(" %lld", (ll)(DS[i]+1)*(DS[i]+1)*ps);
    printf("\nTheorem 25: for D = 35 the largest n < (D+1)^2(D+3)^2 for which the characterization fails is %lld\n", last35); }
  // Theorem 19
  { ll comps=0, primes=0;
    for(ll d=2;;d++){ ll t=3*d*d; if(t*t-d*d-1>N) break;
      for(;t*t-d*d-1<=N;t++){ ll n=t*t-d*d-1;
        if(comp[t+d]){ comps++; if(a[n]>t-2*d+1) fail("Theorem 19, t+d composite", t, d); }
        else { primes++; if(a[n]<t-d) fail("Theorem 19, t+d prime", t, d); } } }
    printf("Theorem 19: a(t^2-d^2-1) <= t-2d+1 if t+d is composite (%lld cases) and >= t-d if t+d is prime (%lld cases), d >= 2, t >= 3d^2, t^2-d^2-1 <= %lld\n", comps, primes, N); }
  // Lemma 21: D*(t) = least D >= 0 such that t+y+e is prime for some y, e >= 1 with y^2 < e(t-y) <= y^2-y+D+1
  { ll tests=0; vector<double> bmax(64,-1); vector<ll> barg(64,0);
    for(ll t=2;t*t<=N;t++){ ll best=t;                       // D_min(y,e) = e(t-y) - y^2 + y - 1 >= y
      for(ll y=1;y<t && y<best;y++){ ll e=y*y/(t-y)+1; while(comp[t+y+e]) e++;
        ll Dm=e*(t-y)-y*y+y-1; if(Dm<best) best=Dm; }
      bool applies=true;                                     // the hypotheses of Lemma 21 for D = D*-1 and D = D*
      for(ll D=best-1;D<=best;D++){ if(D<0) continue; ll k=t-1-D, m=t*t-k+1; if(!(D<=t-3 && m<=2*k*(k+1))) applies=false; }
      if(!applies) continue;
      tests++; if(a[t*t]!=t-best) fail("Lemma 21", t, best);
      int j=0; while((2LL<<j)<=t) j++;                       // 2^j <= t < 2^(j+1)
      double r=best/sqrt((double)t*log((double)t)); if(r>bmax[j]){ bmax[j]=r; barg[j]=t; } }
    printf("Lemma 21: a(t^2) = t - D*(t) for the %lld values of t with t^2 <= %lld to which it applies\n", tests, N);
    for(int j=6;j<64;j++) if(bmax[j]>=0 && (2LL<<j)*(2LL<<j)<=N+1){ ll t=barg[j];
      printf("t in [%lld,%lld]: max (t - a(t^2))/sqrt(t log t) = %.3f at t = %lld, a(t^2) = %d\n", 1LL<<j, (2LL<<j)-1, bmax[j], t, a[t*t]); } }
  // tables for k <= 24
  for(int k=1;k<=24;k++){ ll cnt=0, mx=0, eq=0; for(ll n=1;n<=N;n++){ if(a[n]<=k){ cnt++; mx=n; } if(a[n]==k) eq++; }
    printf("k=%d: |S_k| = %lld, max S_k = %lld, #{n : a(n) = k} = %lld\n", k, cnt, mx, eq); }
  // min a(n)/sqrt(n) on dyadic blocks: compare a^2/n exactly; print floor(10^4 a/sqrt(n))
  for(ll lo=1; 2*lo-1<=N; lo*=2){ ll hi=2*lo-1, bn=lo;
    for(ll n=lo;n<=hi;n++) if((ll)a[n]*a[n]*bn < (ll)a[bn]*a[bn]*n) bn=n;
    ll r4=isqrt(100000000LL*a[bn]*a[bn]/bn);  // floor(10^4 a/sqrt(n)), as floor(sqrt(floor(x))) = floor(sqrt(x))
    printf("block [%lld,%lld]: min a(n)/sqrt(n) = %lld.%04lld at n = %lld, a(n) = %d\n", lo, hi, r4/10000, r4%10000, bn, a[bn]);
    if(lo>=1024){ double best=-1; ll bm=lo;
      for(ll n=lo;n<=hi;n++){ double x=(sqrt((double)n)-a[n])/(sqrt(sqrt((double)n))*log((double)n)); if(x>best){ best=x; bm=n; } }
      printf("block [%lld,%lld]: max (sqrt(n)-a(n))/(n^(1/4) log n) = %.3f at n = %lld, a(n) = %d\n", lo, hi, best, bm, a[bm]); } }
  // Corollary 17: M(n) = max{n mod c : c >= 2, c(c-1) <= n, floor(n/c)+1 prime}; as n mod c < c, the c are tested
  // downwards from the largest c with c(c-1) <= n until c - 1 <= M
  { ll holds=0, n0=N+1;
    for(ll n=1;n<=N;n++){ ll c=(1+isqrt(4*n+1))/2, M=0;    // the largest c with c(c-1) <= n
      if(c*(c-1)>n || (c+1)*c<=n) fail("Corollary 17: largest c", n, c);
      for(;c>=2 && c-1>M;c--){ ll r=n%c; if(r>M && !comp[n/c+1]) M=r; }
      if(a[n]<M+1) fail("Corollary 17: a(n) < M(n)+1", n, M);
      if(n-M<=2*(M+1)*(M+2)){ holds++; if(a[n]!=M+1) fail("Corollary 17: a(n) != M(n)+1", n, M); if(n0>N) n0=n; } else n0=N+1; }
    printf("Corollary 17: a(n) >= M(n)+1 for all n <= %lld, with equality for the %lld values n with n - M(n) <= 2(M(n)+1)(M(n)+2); these include all n in [%lld, %lld]\n", N, holds, n0, N); }
  // Section 8: distribution of X_n = (sqrt(n) - a(n))/(n^(1/4) sqrt(log n)) on the last dyadic block contained in [1, N]
  { ll lo=1; while(4*lo-1<=N) lo*=2; ll hi=2*lo-1; const int NX=6; const double XS[NX]={0.25,0.5,0.75,1.0,1.5,2.0};
    ll below[NX]={0}; double sumX=0;
    for(ll n=lo;n<=hi;n++){ double sq=sqrt((double)n), X=(sq-a[n])/(sqrt(sq)*sqrt(log((double)n))); sumX+=X;
      for(int i=0;i<NX;i++) if(X<XS[i]) below[i]++; }
    printf("block [%lld,%lld]: mean X = %.4f", lo, hi, sumX/(hi-lo+1));
    for(int i=0;i<NX;i++) printf(", #{X < %.2f} = %lld", XS[i], below[i]);
    printf("\n"); }
  if(fails){ printf("CHECK FAILED: %d failures\n", fails); return 1; }
  return 0; }
