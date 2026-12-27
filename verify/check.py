# Helpers for run_all.sh: splits ranges into blocks, and checks the output of the programs against the
# values stated in the paper.  Every check prints what it verified; on any mismatch it prints
# "CHECK FAILED: ..." and exits with status 1.
#   python3 check.py blocks LO HI STEP [EXTRA ...]    print "a b EXTRA..." for blocks partitioning [LO, HI)
#   python3 check.py ranges BLOCKS NEED OUT [WITNESS]  output of `finite range` / `verify2.py range`
#   python3 check.py exact OUT                         output of `finite exact 1500 24`
#   python3 check.py kappa OUT                         output of `kappa 2250000 24`
#   python3 check.py index OUT                         output of `index 16777215`
#   python3 check.py sample OUT                        output of `sample 24 34 100000 1`
import re, sys
from math import isqrt

# Theorem 1: the n >= 1 with D_n^+ = 1, and b_1, ..., b_24
EXCEPTIONS = [1, 2, 4, 6, 10, 11, 12, 15, 16, 28, 29, 30, 35, 36, 58, 59, 60, 69, 70, 78, 79, 80, 174,
              190, 191, 192]
B = [192, 1080, 2014, 2430, 3360, 5076, 5796, 11824, 13440, 13440, 15438, 17748, 26640, 26640, 32128, 32130,
     37570, 44516, 44520, 53760, 62616, 62618, 63596, 75140]
# Theorem 1: omega(D_{b_k}^+) = k - 1, except for these k, where b_k = b_{k-1} and omega(D_{b_k}^+) = k - 2
B_REPEAT = [10, 14]
# Corollary 4: k -> (|S_k|, max S_k)
TABLE = {1: (10, 60), 2: (29, 190), 3: (59, 392), 4: (88, 393), 5: (125, 904), 6: (164, 905),
         7: (211, 906), 8: (258, 907), 9: (310, 908), 10: (368, 1089), 11: (433, 2080), 12: (502, 2387),
         13: (574, 2952), 14: (646, 2953), 15: (720, 2954), 16: (795, 2955), 17: (874, 2956), 18: (957, 2957),
         19: (1048, 2958), 20: (1133, 3763), 21: (1225, 3764), 22: (1317, 3765), 23: (1408, 3766),
         24: (1503, 4775)}
# Section 8: j -> (floor(1000 min a(n)/sqrt(n)), n, a(n)) on the block [2^j, 2^(j+1))
BLOCKS = {12: (347, 4775, 24), 13: (347, 13900, 41), 14: (373, 20116, 53), 15: (441, 38830, 87),
          16: (497, 75898, 137), 17: (536, 156031, 212), 18: (589, 262699, 302), 19: (631, 533686, 461),
          20: (656, 1249093, 734), 21: (710, 3068923, 1244), 22: (743, 4392127, 1558), 23: (761, 8469236, 2217)}
# Section 7: Theorem 10 is checked for all k <= K10, Corollary 11 for n <= N11 (at the primes p with p^2 - 1 <= N11),
# its last two statements for k <= K11
K10, N11, P11, K11 = 4092, 16777215, 564, (4093, 4095)
# Section 8, Conjecture 26: j -> (max (sqrt(n) - a(n))/(n^(1/4) log n) to 3 places, n, a(n)) on the block [2^j, 2^(j+1))
BLOCKS2 = {10: ('0.666', 2024, 11), 11: ('0.702', 2952, 13), 12: ('0.655', 8083, 34), 13: ('0.742', 13900, 41),
           14: ('0.753', 20116, 53), 15: ('0.742', 38830, 87), 16: ('0.751', 102448, 165), 17: ('0.770', 156031, 212),
           18: ('0.745', 262699, 302), 19: ('0.794', 770418, 559), 20: ('0.817', 1249093, 734),
           21: ('0.812', 3068923, 1244), 22: ('0.789', 7711991, 2118), 23: ('0.806', 8469236, 2217)}
# Section 8, Theorem 22: j -> (max (t - a(t^2))/sqrt(t log t), t, a(t^2)) for 2^j <= t < 2^(j+1)
SQUARES = {6: ('1.439', 123, 88), 7: ('1.806', 237, 172), 8: ('2.432', 435, 310), 9: ('2.923', 808, 593),
           10: ('3.396', 1646, 1271), 11: ('3.782', 3063, 2470)}
# Section 8: the number of cases checked by `index 16777215`; Corollary 17 applies to all n in [COR17, N11]
CASES = {'lemmas': (12240, 403988525), 'thm16': 232208577, 'cor17': 16754442, 'cor18': 12202677, 'thm19': (82493, 12287),
         'lem21': 3959}
COR17 = 1802378
# Section 8, Theorem 25: #{n <= N11 : a(n) > floor(sqrt n) - D} for D in THM25_D, and the largest n < (D+1)^2(D+3)^2
# for which the characterization fails when D = 35
THM25_D = (0, 1, 2, 5, 10, 20)
THM25 = ((564, 2254, 5069, 20012, 66277, 236147), 1575019)
# Section 8, the table after Conjecture 26: the proportion of n with X_n = (sqrt(n) - a(n))/(n^(1/4) sqrt(log n)) < x,
# for all n in [2^23, 2^24) (from `index`) and for 10^5 values of n in [2^34, 2^35) (from `sample`), and the mean of X_n
XS = ['0.25', '0.50', '0.75', '1.00', '1.50', '2.00']
DIST = {23: (['.061', '.224', '.441', '.650', '.912', '.988'], '0.863'),
        34: (['.058', '.219', '.428', '.635', '.898', '.983'], '0.884')}
# Section 8: `sample` checks Corollary 17 against (7.1) for this many n <= 3000; for j = 34 the mean of N_D(n) is within
# 2% of x^2 for every x in XS
SAMPLE_SMALL, SAMPLE_J, SAMPLE_COUNT = 1387, (24, 26, 28, 30, 32, 34), 100000


def fail(msg):
    print('CHECK FAILED:', msg, flush=True)
    sys.exit(1)


def blocks(lo, hi, step, extra):
    a = lo
    while a < hi:
        b = min((a // step + 1) * step, hi)
        print(a, b, *extra)
        a = b


def ranges(blockfile, need, outfile, witness=None):
    want = [tuple(map(int, line.split()[:2])) for line in open(blockfile)]
    if not want:
        fail('no blocks in %s' % blockfile)
    if any(want[i][1] != want[i + 1][0] for i in range(len(want) - 1)):
        fail('the blocks do not partition the range')
    got = {}
    for line in open(outfile):
        m = re.fullmatch(r's in \[(\d+),(\d+)\): omega >= (-?\d+) \(worst s=(\d+)\)', line.strip())
        if not m:
            fail('unexpected output line %r' % line)
        a, b, w, ws = map(int, m.groups())
        if (a, b) in got:
            fail('block [%d,%d) reported twice' % (a, b))
        got[(a, b)] = (w, ws)
    if set(got) != set(want):
        fail('missing or unexpected blocks: %s' % sorted(set(want) ^ set(got))[:10])
    worst = min(w for w, _ in got.values())
    if worst < need:
        bad = sorted(k for k, (w, _) in got.items() if w < need)
        fail('omega >= %d only, in blocks %s (need %d)' % (worst, bad[:10], need))
    if witness is not None:
        first = min(want)
        if got[first] != (need, witness):
            fail('first block %s: expected minimum %d first at s = %d, got %s' % (first, need, witness,
                                                                                   got[first]))
    print('%d blocks, %d <= s < %d: omega >= %d everywhere (need %d)%s: OK'
          % (len(want), want[0][0], want[-1][1], worst, need,
             '; minimum first attained at s = %d' % witness if witness is not None else ''))


def exact(outfile):
    text = open(outfile).read()
    m = re.search(r'^omega=0: count (\d+), largest (\d+) :((?: \d+)*)$', text, re.M)
    if not m:
        fail('no list of exceptions in the output')
    ex = list(map(int, m.group(3).split()))
    if ex != EXCEPTIONS or int(m.group(1)) != len(EXCEPTIONS):
        fail('exceptions %s differ from %s' % (ex, EXCEPTIONS))
    b = [int(re.search(r'^b_%d = (\d+)$' % k, text, re.M).group(1)) for k in range(1, len(B) + 1)]
    if b != B:
        fail('b_k = %s, expected %s' % (b, B))
    # omega(D_{b_k}^+): b_k is the largest n with omega(D_n^+) = j for exactly one j < k
    largest = [int(re.search(r'^omega=%d: count \d+, largest (\d+)' % j, text, re.M).group(1)) for j in range(len(B))]
    for k in range(1, len(B) + 1):
        j = largest.index(B[k - 1])
        if j != (k - 2 if k in B_REPEAT else k - 1) or B[k - 1] != max(largest[:k]):
            fail('omega(D_{b_%d}^+) = %d' % (k, j))
    print('the 26 exceptions, b_1, ..., b_24 = %s, and omega(D_{b_k}^+) = k - 1 (k - 2 for k in %s): OK'
          % (B, B_REPEAT))


def kappa(outfile):
    text = open(outfile).read()
    for k, (size, mx) in TABLE.items():
        m = re.search(r'^k=%d: largest m with kappa\(m\)<=k: \d+, max S_k = (\d+), \|S_k\| = (\d+)$' % k,
                      text, re.M)
        if not m:
            fail('no output for k = %d' % k)
        if (int(m.group(2)), int(m.group(1))) != (size, mx):
            fail('k = %d: |S_k| = %s, max = %s; expected %d, %d' % (k, m.group(2), m.group(1), size, mx))
    print('table of Corollary 4 (k <= 24): OK')


def primepi(x):
    """The number of primes <= x, by a sieve."""
    if x < 2:
        return 0
    comp = bytearray(x + 1)
    for p in range(2, isqrt(x) + 1):
        if not comp[p]:
            comp[p * p::p] = b'\x01' * len(range(p * p, x + 1, p))
    return sum(1 for p in range(2, x + 1) if not comp[p])


def extremal(N):
    """The number of n <= N of the four forms of Corollary 18, that is, with a(n) = ceil(sqrt(n+2)) - 1."""
    L = isqrt(N + 2) + 3
    comp = bytearray(L + 1)
    S = set()
    for p in range(2, L + 1):
        if comp[p]:
            continue
        comp[p * p::p] = b'\x01' * len(range(p * p, L + 1, p))
        for v in (p * p - 1, p * p - 2, p * (p - 1) - 1, p * (p - 2) - 1):
            if 1 <= v <= N:
                S.add(v)
    return len(S)


def index(outfile):
    text = open(outfile).read()
    if 'CHECK FAILED' in text:
        fail('the program index reported a failure')
    if not re.search(r'^a\(n\) for n <= %d; the first 86 values agree with OEIS A366189; recomputed without '
                     r'shortcuts for n <= 3000$' % N11, text, re.M):
        fail('index: computation of a(n)')
    if not re.search(r'^Corollary 11: a\(n\) <= ceil\(sqrt\(n\+2\)\)-1 for all n <= %d, and a\(p\^2-1\) = p for the '
                     r'%d primes p with p\^2-1 <= %d$' % (N11, P11, N11), text, re.M):
        fail('index: Corollary 11')
    if not re.search(r'^Corollary 11: the least n with a\(n\) = k is kq-1 for all k <= %d; S_k contains 1, \.\.\., '
                     r'k\^2\+2k-1, and k\^2\+2k iff k\+1 is not a prime, for all k <= %d$' % K11, text, re.M):
        fail('index: Corollary 11, the least n with a(n) = k')
    if not re.search(r'^Theorem 10: the least n with a\(n\) > k is \(k\+1\)p_k - 1 for all k <= %d$' % K10, text, re.M):
        fail('index: Theorem 10')
    prev = 0
    for k, (size, mx) in TABLE.items():
        m = re.search(r'^k=%d: \|S_k\| = (\d+), max S_k = (\d+), #\{n : a\(n\) = k\} = (\d+)$' % k, text, re.M)
        if not m or tuple(map(int, m.groups())) != (size, mx, size - prev):
            fail('index: k = %d' % k)
        prev = size
    for j, (r, n, a) in BLOCKS.items():
        m = re.search(r'^block \[%d,%d\]: min a\(n\)/sqrt\(n\) = 0\.(\d{4}) at n = (\d+), a\(n\) = (\d+)$'
                      % (2 ** j, 2 ** (j + 1) - 1), text, re.M)
        if not m or (int(m.group(1)) // 10, int(m.group(2)), int(m.group(3))) != (r, n, a):
            fail('index: block %d' % j)
    checks = [
        (r'Lemmas 14 and 15: checked for all m <= 2000, all primes p <= m\+1 and all k <= m \(%d and %d cases\)'
         % CASES['lemmas'], 'Lemmas 14 and 15'),
        (r'Theorem 16: agrees with \(7\.1\) for all n <= 20000 \(trying all c <= n for n <= 1000\) and all k with '
         r'm <= 2k\(k\+1\), and for all n <= %d at k = a\(n\), a\(n\)-1 \(%d tests\)' % (N11, CASES['thm16']), 'Theorem 16'),
        (r'Corollary 17: a\(n\) >= M\(n\)\+1 for all n <= %d, with equality for the %d values n with '
         r'n - M\(n\) <= 2\(M\(n\)\+1\)\(M\(n\)\+2\); these include all n in \[%d, %d\]'
         % (N11, CASES['cor17'], COR17, N11), 'Corollary 17'),
        (r'Corollary 18: a\(AB-1\) >= A for all primes B and 1 <= A <= B with AB-1 <= %d \(%d pairs\)'
         % (N11, CASES['cor18']), 'Corollary 18'),
        (r'Corollary 18: a\(n\) = ceil\(sqrt\(n\+2\)\)-1 iff n\+1 or n\+2 is the square of a prime p, or '
         r'n\+1 = p\(p-1\) or n\+1 = p\(p-2\), for all n <= %d \(%d such n\)' % (N11, extremal(N11)),
         'Corollary 18, the n with a(n) = ceil(sqrt(n+2))-1'),
        (r'Theorem 25: a\(n\) > floor\(sqrt n\) - D iff n = p\(p-delta\) - t with t >= 1, t \+ ceil\(delta/2\) <= D\+1, '
         r'for all D <= 62 and \(D\+1\)\^2\(D\+3\)\^2 <= n <= %d, and for D <= 1 and all n <= %d' % (N11, N11),
         'Theorem 25'),
        (r'Theorem 25: #\{n <= %d : a\(n\) > floor\(sqrt n\) - D\} for D = 0, 1, 2, 5, 10, 20: %s; '
         r'\(D\+1\)\^2 pi\(sqrt N\): %s' % (N11, ' '.join(map(str, THM25[0])),
                                         ' '.join(str((d + 1) ** 2 * primepi(isqrt(N11))) for d in THM25_D)),
         'Theorem 25, the counts'),
        (r'Theorem 25: for D = 35 the largest n < \(D\+1\)\^2\(D\+3\)\^2 for which the characterization fails is %d'
         % THM25[1], 'Theorem 25, the bound for n'),
        (r'Theorem 19: a\(t\^2-d\^2-1\) <= t-2d\+1 if t\+d is composite \(%d cases\) and >= t-d if t\+d is prime '
         r'\(%d cases\), d >= 2, t >= 3d\^2, t\^2-d\^2-1 <= %d' % (CASES['thm19'] + (N11,)), 'Theorem 19'),
        (r'Lemma 21: a\(t\^2\) = t - D\*\(t\) for the %d values of t with t\^2 <= %d to which it applies'
         % (CASES['lem21'], N11), 'Lemma 21')]
    for pattern, name in checks:
        if not re.search('^' + pattern + '$', text, re.M):
            fail('index: ' + name)
    for j, (r, n, a) in BLOCKS2.items():
        if not re.search(r'^block \[%d,%d\]: max \(sqrt\(n\)-a\(n\)\)/\(n\^\(1/4\) log n\) = %s at n = %d, a\(n\) = %d$'
                         % (2 ** j, 2 ** (j + 1) - 1, re.escape(r), n, a), text, re.M):
            fail('index: block %d, Conjecture 26' % j)
    for j, (r, t, a) in SQUARES.items():
        if not re.search(r'^t in \[%d,%d\]: max \(t - a\(t\^2\)\)/sqrt\(t log t\) = %s at t = %d, a\(t\^2\) = %d$'
                         % (2 ** j, 2 ** (j + 1) - 1, re.escape(r), t, a), text, re.M):
            fail('index: squares, block %d' % j)
    lo, hi = 2 ** 23, 2 ** 24 - 1
    m = re.search(r'^block \[%d,%d\]: mean X = (\d\.\d{4})' % (lo, hi)
                  + ''.join(r', #\{X < %s\} = (\d+)' % x for x in XS) + '$', text, re.M)
    if not m:
        fail('index: distribution on [2^23, 2^24)')
    counts = list(map(int, m.groups()[1:]))
    if (['%.3f' % (c / (hi - lo + 1)) for c in counts] != ['0' + v for v in DIST[23][0]]
            or '%.3f' % float(m.group(1)) != DIST[23][1]):
        fail('index: distribution on [2^23, 2^24) differs from the table')
    print('Theorem 10 (k <= %d), Corollary 11 (n <= %d), the table of Corollary 4 from a(n), Lemmas 14 and 15, '
          'Theorems 16, 19 and 25, Corollaries 17 and 18, Lemma 21, the data of Section 8: OK' % (K10, N11))


def sample(outfile):
    text = open(outfile).read()
    if 'CHECK FAILED' in text:
        fail('the program sample reported a failure')
    if not re.search(r'^a\(n\) = M\(n\) \+ 1 agrees with \(7\.1\) for the %d values n <= 3000 with '
                     r'n - M\(n\) <= 2\(M\(n\)\+1\)\(M\(n\)\+2\)$' % SAMPLE_SMALL, text, re.M):
        fail('sample: Corollary 17 for n <= 3000')
    for j in SAMPLE_J:
        m = re.search(r'^j=%d: %d values of n in \[2\^%d, 2\^%d\), mean X = (\d\.\d{4})\n'
                      % (j, SAMPLE_COUNT, j, j + 1)
                      + ''.join(r'  x=%s below=(\d+) sumN=(\d+)\n' % x for x in XS), text, re.M)
        if not m:
            fail('sample: no output for j = %d' % j)
        if j in DIST:
            below = [int(m.group(2 + 2 * i)) for i in range(len(XS))]
            if (['%.3f' % (b / SAMPLE_COUNT) for b in below] != ['0' + v for v in DIST[j][0]]
                    or '%.3f' % float(m.group(1)) != DIST[j][1]):
                fail('sample: distribution for j = %d differs from the table' % j)
        if j == SAMPLE_J[-1]:
            for i, x in enumerate(XS):
                mean = int(m.group(3 + 2 * i)) / SAMPLE_COUNT
                if abs(mean / float(x) ** 2 - 1) >= 0.02:
                    fail('sample: j = %d, x = %s: mean of N_D(n) = %.4f, not within 2%% of x^2' % (j, x, mean))
    print('Corollary 17 for n <= 3000 and for %d values of n in each [2^j, 2^(j+1)), j = %s; the distribution for '
          'j = 34 and the mean of N_D(n): OK' % (SAMPLE_COUNT, ', '.join(map(str, SAMPLE_J))))


if __name__ == '__main__':
    cmd, args = sys.argv[1], sys.argv[2:]
    if cmd == 'blocks':
        blocks(int(args[0]), int(args[1]), int(args[2]), args[3:])
    elif cmd == 'ranges':
        ranges(args[0], int(args[1]), args[2], int(args[3]) if len(args) > 3 else None)
    elif cmd == 'exact':
        exact(args[0])
    elif cmd == 'kappa':
        kappa(args[0])
    elif cmd == 'index':
        index(args[0])
    elif cmd == 'sample':
        sample(args[0])
    else:
        fail('unknown command %s' % cmd)
