"""Hermetic computation of every computed number in the manuscript.

Runs hermetically and reads only `lean-snapshot/` (a byte copy
of the committed Lean library, pinned below to the SHA-256 digests in its own
kernel receipt). It never reads the manuscript or its configuration files.
The Section 1 Python box is reproduced line for line in
`run_python_box` and executed here.

What it computes, each from first principles:
  * an exact chromatic-number grid of G(n, k), by exact maximum clique
    (Bron--Kerbosch) and a colouring search with that many colours, with no
    use of the closed form, compared afterwards with pi(floor(n / 2^k)) + 1;
  * the 46 plateau certificates of PlateauCerts.lean: the nonisolated
    vertex enumeration (a port of the Lean enumerator), brute-force agreement
    with the definition of nonisolated where the order is small, and
    properness of every Lean colour list by direct gcd and Omega;
  * the 18 nested Hall checks of NestedCerts.lean (a port of checkNC), with
    their minimum surplus;
  * the two histogram power tables of HistCerts.lean, exactly in integers;
  * the Regime 5 coefficient ledger in exact rationals, the six finite
    Euler-product bounds of AnalyticTailCerts.lean in floating point, a
    rational bracket of Chebyshev's constant, and the observed ratio
    pi(x) log x / x on [D0, 2^24] against the Lean constants;
  * the four-class vertex shares at k = 4;
  * the clique number for omega(gcd(x, y)) = 1 (distinct primes) at n = 8;
  * the Lean census: files, lines, axioms, Sanity tests, comparator items.
"""

# Standard Library
from fractions import Fraction
import hashlib
from itertools import accumulate
import json
import math
from pathlib import Path
import re

# First Party
from ouropen_emit import Emitter

HERE = Path(__file__).resolve().parent
SNAP = HERE / 'lean-snapshot'
LIB = SNAP / 'GcdOmegaGraphChromaticNumber'


def lean_text(name):
    return (LIB / name).read_text(encoding='utf-8')


def sha256_of(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


# --------------------------------------------------------------------------
# Primes
# --------------------------------------------------------------------------


def sieve(limit):
    """Bytearray sieve of Eratosthenes on [0, limit]."""
    isp = bytearray([1]) * (limit + 1)
    isp[0] = isp[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if isp[i]:
            isp[i * i::i] = bytes(len(range(i * i, limit + 1, i)))
    return isp


def big_omega(m):
    """Omega(m): prime factors of m >= 1 counted with multiplicity."""
    c, p = 0, 2
    while p * p <= m:
        while m % p == 0:
            m //= p
            c += 1
        p += 1
    return c + (m > 1)


# --------------------------------------------------------------------------
# Exact chromatic numbers on a small grid (formula-free)
# --------------------------------------------------------------------------


def max_clique(nbr, verts):
    """Clique number by Bron--Kerbosch with pivoting."""
    best = [0]

    def expand(size, cand, excl):
        if not cand and not excl:
            best[0] = max(best[0], size)
            return
        if size + len(cand) <= best[0]:
            return
        piv = max(cand | excl, key=lambda w: len(nbr[w] & cand))
        for v in list(cand - nbr[piv]):
            expand(size + 1, cand & nbr[v], excl & nbr[v])
            cand = cand - {v}
            excl = excl | {v}

    expand(0, set(verts), set())
    return best[0]


def colour_with(nbr, verts, c):
    """A proper c-colouring by DSATUR backtracking, or None."""
    col = {}

    def go():
        pick, best_key = None, None
        for v in verts:
            if v in col:
                continue
            key = (len({col[u] for u in nbr[v] if u in col}), len(nbr[v]))
            if best_key is None or key > best_key:
                pick, best_key = v, key
        if pick is None:
            return True
        used = {col[u] for u in nbr[pick] if u in col}
        for a in range(c):
            if a not in used:
                col[pick] = a
                if go():
                    return True
                del col[pick]
        return False

    return dict(col) if go() else None


def exact_chi(n, k):
    """chi(G(n, k)) = omega(G(n, k)), certified by a clique and a colouring."""
    verts = list(range(1, n + 1))
    nbr = {
        x: {y for y in verts if y != x and big_omega(math.gcd(x, y)) == k}
        for x in verts
    }
    w = max_clique(nbr, verts)
    col = colour_with(nbr, verts, w)
    assert col is not None, (n, k)
    assert all(col[x] != col[y] for x in verts for y in nbr[x])
    edges = sum(len(s) for s in nbr.values()) // 2
    return w, edges


def distinct_prime_clique(n, k):
    """Clique number for gcd(x, y) with exactly k distinct prime factors."""
    def omega(m):
        return sum(m % p == 0 and big_omega(p) == 1 for p in range(2, m + 1))

    verts = list(range(1, n + 1))
    nbr = {
        x: {y for y in verts if y != x and omega(math.gcd(x, y)) == k}
        for x in verts
    }
    return max_clique(nbr, verts)


# --------------------------------------------------------------------------
# Regime 2: plateau certificates (PlateauCerts.lean)
# --------------------------------------------------------------------------


def plateau_data():
    src = lean_text('PlateauCerts.lean')
    cols = {
        int(q): [int(c) for c in body.split(',')]
        for q, body in re.findall(
            r'def cols_(\d+) : List ℕ :=\s*\[([^\]]*)\]', src)
    }
    steps = [
        tuple(map(int, m)) for m in re.findall(
            r'checkPlateauStep (\d+) (\d+) (\d+) cols_\d+ = true', src)
    ]
    return steps, cols


def min_k(q):
    """Least K >= 0 with 2^K q <= 3^K."""
    K = 0
    while (1 << K) * q > 3**K:
        K += 1
    return K


def enum_noniso(q, K, isp):
    """Port of the Lean enumerator `enumNonIso q K`: the nonisolated
    vertices 2^v * (odd primes < q) of G(2^K q - 1, K) in the Lean order."""
    N = (1 << K) * q - 1
    fuel0 = K + q + 2
    odd = [p for p in range(3, q) if isp[p]]
    out = []

    def twos(s, ps, v, val):
        fuel = fuel0
        while fuel > 0 and val <= N:
            if K + 1 <= v + s or 2 * val <= N:
                out.append((v, ps))
            fuel -= 1
            v += 1
            val *= 2

    def rec(rem, start, prod, s, ps):
        if rem == 0:
            return
        v0 = max(K - s, 0)
        twos(s, ps, v0, (1 << v0) * prod)
        lim = N >> max(K - s - 1, 0)
        for i in range(start, len(odd)):
            p = odd[i]
            if lim < prod * p:
                break
            rec(rem - 1, i, prod * p, s + 1, ps + (p, ))

    rec(K, 0, 1, 0, ())
    return N, [(1 << v) * math.prod(ps) for v, ps in out]


def plateau_certs(isp, pi_of, brute_limit):
    steps, cols = plateau_data()
    out = []
    for p_prev, q, K in steps:
        N, verts = enum_noniso(q, K, isp)
        col = cols[q]
        assert len(verts) == len(col) == len(set(verts)), q
        assert p_prev < q and isp[p_prev] and isp[q]
        assert all(isp[r] == 0 for r in range(p_prev + 1, q))
        assert (1 << K) * q <= 3**K and K == min_k(q)
        palette = pi_of(q - 1) + 1
        assert max(col) < palette
        # properness: same-coloured vertices are never adjacent in G(N, K)
        classes = {}
        for x, c in zip(verts, col):
            classes.setdefault(c, []).append(x)
        for members in classes.values():
            for i, x in enumerate(members):
                for y in members[i + 1:]:
                    assert big_omega(math.gcd(x, y)) != K, (q, x, y)
        brute = N <= brute_limit
        if brute:
            om = [0] + [big_omega(m) for m in range(1, N + 1)]
            nonis = [
                x for x in range(1, N + 1) if om[x] >= K and any(
                    y != x and om[math.gcd(x, y)] == K
                    for y in range(1, N + 1))
            ]
            assert nonis == sorted(verts), q
        out.append(dict(q=q, K=K, N=N, size=len(verts), palette=palette,
                        brute=brute))
    return out


# --------------------------------------------------------------------------
# Regime 3: nested Hall checks (NestedCheck.lean, NestedCerts.lean)
# --------------------------------------------------------------------------


def nc_cuts():
    body = re.search(r'def ncCuts : List \(ℕ × ℕ\) :=\s*\[(.*?)\]',
                     lean_text('NestedCheck.lean'), re.S).group(1)
    return [tuple(map(int, t)) for t in re.findall(r'\((\d+), (\d+)\)', body)]


def nc_pairs():
    pairs = [
        tuple(map(int, m)) for m in re.findall(
            r'checkNC (\d+) (\d+) = true', lean_text('NestedCerts.lean'))
    ]
    for (_, b), (c, _) in zip(pairs, pairs[1:]):
        assert b == c
    return pairs


def nc_check(X, Y, cuts, PI, odd_small):
    """(minimum Hall surplus, node count) of the Lean checker `checkNC X Y`.
    For X <= Y, the case of all calls here, `checkNC X Y` returns true
    exactly when the surplus is nonnegative. For X > Y it returns false."""
    pi_sq = PI[math.isqrt(Y)]
    beta = pi_sq + 1
    nodes = []
    prs = [p for p in odd_small if p * p <= 2 * Y]
    stack = [(0, 1, 1, 0)]
    while stack:
        start, prod, pow2, sig = stack.pop()
        for j in range(start, len(prs)):
            p = prs[j]
            if 2 * Y * pow2 < prod * p * p:
                break
            np_, n2 = prod * p, pow2 * 2
            f = PI[p] - 1
            s2 = sig + f
            t = (Y * n2) // np_
            b = 0
            for i, (cn, cd) in enumerate(cuts):
                if cn * n2 <= np_ * cd:
                    b = i
            nodes.append((PI[t], f, s2, b, max(0, PI[math.isqrt(t)] - f)))
            stack.append((j, np_, n2, s2))
    live = [(t, f, s) for t, f, s, _, _ in nodes if f < t]

    def lmax(c):
        best = beta
        for t, f, s in live:
            li = t if t < c else c
            if f < li and beta + s + li - 1 > best:
                best = beta + s + li - 1
        return best

    l0 = lmax(PI[(2 * Y) // 3])
    cut = [
        max(lmax(PI[(Y * cd) // cn]), PI[(Y * cd) // cn], pi_sq)
        for cn, cd in cuts
    ]
    high = [0] * len(cuts)
    for *_, b, h in nodes:
        high[b] += h
    bx = PI[X]
    sur = [bx - l0] + [
        bx - ci - sum(h for c2, h in zip(cut, high) if ci <= c2) for ci in cut
    ]
    return min(sur), len(nodes)


# --------------------------------------------------------------------------
# Regime 4: dyadic histogram power tables (HistCerts.lean)
# --------------------------------------------------------------------------


def hc_blocks():
    src = lean_text('HistCerts.lean')
    tables = {
        name: [int(x) for x in body.replace('\n', ' ').split(',')]
        for name, body in re.findall(
            r'private def (a(?:Lo|Hi)\d+) : List ℕ :=\s*\[([^\]]*)\]', src)
    }
    return [(int(g), int(lo), int(hi), tables[a], tables[b])
            for g, lo, hi, a, b in re.findall(
                r'checkHCBlock (\d+) (\d+) (\d+) (\w+) (\w+) = true', src)]


def hc_scale():
    m = re.search(r'let target := \(1 <<< r\) \* (\d+) \^ g',
                  lean_text('HistCheck.lean'))
    return int(m.group(1))


def check_power_table(g, lo_tab, hi_tab, scale):
    """lo_i = floor(scale 2^(i/g)) and hi_i = ceil(scale 2^(i/g)) exactly."""
    assert len(lo_tab) == len(hi_tab) == g
    for i, (lo, hi) in enumerate(zip(lo_tab, hi_tab)):
        target = scale**g * (1 << i)
        assert lo**g <= target <= hi**g, (g, i)
        assert hi - lo <= 1
        assert (lo + 1)**g > target or lo**g == target
    return True


def small_v_prefixes(odd_small):
    """Nonempty nondecreasing odd-prime lists Q with w(Q) = prod(q/2) < 4."""
    out = []

    def rec(start, prod, length, cur):
        for idx in range(start, len(odd_small)):
            p = odd_small[idx]
            if Fraction(prod * p, 2**(length + 1)) >= 4:
                break
            out.append(cur + (p, ))
            rec(idx, prod * p, length + 1, cur + (p, ))

    rec(0, 1, 0, ())
    return out


# --------------------------------------------------------------------------
# Regime 5 and Chebyshev: constants read from the Lean sources
# --------------------------------------------------------------------------


def lean_frac(src, num, den):
    """Fraction num/den, asserting the Lean source writes it."""
    assert re.search(r'\(%d / %d : ℝ\)' % (num, den), src), (num, den)
    return Fraction(num, den)


def thousandths(src, pattern):
    """All distinct numerators n of `(n / 1000 : ℝ)` matching pattern."""
    return sorted({int(m) for m in re.findall(pattern, src)})


def log_bracket(num, den, terms=24):
    """Rational bracket of log(num/den), num > den > 0 (atanh series)."""
    x = Fraction(num - den, num + den)
    s = sum(x**(2 * j + 1) / (2 * j + 1) for j in range(terms))
    rem = x**(2 * terms + 1) / (2 * terms + 1) / (1 - x * x)
    return 2 * s, 2 * (s + rem)


def chebyshev_a():
    """Bracket of A = log(2^(1/2) 3^(1/3) 5^(1/5) 30^(-1/30))
    = 11/10 log 2 + 3/10 log(3/2) + 1/6 log(5/4)."""
    l2, u2 = log_bracket(2, 1)
    l32, u32 = log_bracket(3, 2)
    l54, u54 = log_bracket(5, 4)
    w = (Fraction(11, 10), Fraction(3, 10), Fraction(1, 6))
    lo = w[0] * l2 + w[1] * l32 + w[2] * l54
    hi = w[0] * u2 + w[1] * u32 + w[2] * u54
    assert hi - lo < Fraction(1, 10**11)
    return lo, hi


def fixed(fr, places):
    """Decimal string of a Fraction with `places` digits (exact rounding)."""
    scaled = round(fr * 10**places)
    s = str(scaled).rjust(places + 1, '0')
    return s[:-places] + '.' + s[-places:]


def regime5_ledger():
    """The Regime 5 coefficients as AnalyticTail.lean writes them, with
    every inequality that chains them checked in exact rationals."""
    src = lean_text('AnalyticTail.lean')
    cheb = lean_text('Chebyshev.lean')
    g_num = re.search(r'set G : ℕ := ⌊\((\d+) / (\d+) : ℝ\) \* RL⌋₊', src)
    c_num = re.search(r'set C : ℕ := ⌊\((\d+) / (\d+) : ℝ\) \* RL⌋₊', src)
    b_num = re.search(r'have hB_lo : \((\d+) / (\d+) : ℝ\) \* RL', src)
    h_num = re.search(
        r'theorem card_heavy_le_analytic[\s\S]*?\(s\.card : ℝ\) ≤ '
        r'\((\d+) / (\d+) : ℝ\)', src)
    p23 = re.search(r'⌊2 \* \(R : ℝ\) / 3⌋₊ : ℝ\) ≤ \((\d+) / (\d+) : ℝ\)',
                    src)
    p14 = re.search(r'⌊\(R : ℝ\) / 4⌋₊ : ℝ\) ≤ \((\d+) / (\d+) : ℝ\)', src)
    l23 = re.search(r'have hlog_lo : \((\d+) / (\d+) : ℝ\) \* L ≤ '
                    r'Real\.\w+ \(2', src)
    l14 = re.search(r'have hlog_lo : \((\d+) / (\d+) : ℝ\) \* L ≤ '
                    r'Real\.\w+ \(\(R', src)
    beta = re.search(r'have hbeta_le : .*? ≤ \((\d+) / (\d+) : ℝ\) \* RL',
                     src)
    light = re.search(r'\+ \((\d+) / (\d+) : ℝ\) \* RL', src)
    c = {}
    for key, m in (('G', g_num), ('C', c_num), ('B', b_num), ('heavy', h_num),
                   ('p23', p23), ('p14', p14), ('log23', l23),
                   ('log14', l14), ('beta', beta), ('light', light)):
        assert m is not None, key
        c[key] = Fraction(int(m.group(1)), int(m.group(2)))
    lo8 = re.search(r'theorem pi_lower_1e8[\s\S]*?\((\d+) / (\d+) : ℝ\)', cheb)
    hi8 = re.search(r'theorem pi_upper_1e8[\s\S]*?\((\d+) / (\d+) : ℝ\)', cheb)
    c['pi_lo'] = Fraction(int(lo8.group(1)), int(lo8.group(2)))
    c['pi_hi'] = Fraction(int(hi8.group(1)), int(hi8.group(2)))
    l2, u2 = log_bracket(2, 1)
    l32, u32 = log_bracket(3, 2)
    e48 = re.search(r'\(2 : ℚ\) \^ (\d+) ≤ R\)', src)
    c['e48'] = int(e48.group(1))
    c['L0'] = c['e48'] * l2
    # log(2R/3) >= 0.984 L and log(R/4) >= 0.958 L for L >= 48 log 2
    assert u32 <= (1 - c['log23']) * c['L0']
    assert 2 * u2 <= (1 - c['log14']) * c['L0']
    # pi(2R/3) and pi(R/4) through the 10^8 upper bound
    assert c['pi_hi'] * 2 / (3 * c['log23']) <= c['p23']
    assert c['pi_hi'] / (4 * c['log14']) <= c['p14']
    # light colours sit under G, neighbour colours for V >= 4 under C
    c['light_sum'] = c['beta'] + c['p23'] + c['light']
    c['core_sum'] = c['beta'] + c['p14'] + c['light']
    assert c['light_sum'] <= c['G'] and c['core_sum'] <= c['C']
    # small-V heavy count <= 6 sqrt R <= 6 beta / 2 (R/L)
    c['smallV'] = 6 * c['beta'] / 2
    c['hall_small'] = c['smallV'] + c['G']
    c['hall_big'] = c['heavy'] + c['C']
    assert c['hall_small'] <= c['B'] and c['hall_big'] <= c['B']
    # floor loss: 0.920 R <= 0.921 floor(R) for R >= 921
    assert c['B'] < c['pi_lo']
    c['L0_floor2'] = Fraction(math.floor(c['L0'] * 100), 100)
    return c


def chebyshev_constants():
    """The five explicit pi(x) constants of Chebyshev.lean, by theorem."""
    cheb = lean_text('Chebyshev.lean')
    out = {}
    for name in ('pi_lower_524288', 'pi_upper_524288', 'pi_lower_1e8',
                 'pi_upper_1e8', 'pi_upper_exp100'):
        m = re.search(r'theorem %s[\s\S]*?\((\d+) / (\d+) : ℝ\)' % name, cheb)
        out[name] = Fraction(int(m.group(1)), int(m.group(2)))
    a_lean = re.search(r'\(0\.(\d+) : ℝ\) - 5 \* L₁ / x₀', cheb).group(1)
    out['A_lean'] = Fraction(int(a_lean), 10**len(a_lean))
    core = lean_text('ChebyshevCore.lean')
    lo = re.search(r'theorem psi_lower \{x : ℝ\} \(hx : (\d+) ≤ x\) :\s*'
                   r'\((\d+\.\d+) : ℝ\) \* x - (\d+) \* Real\.\w+ x '
                   r'\+ (\d+\.\d+) ≤ psi x', core)
    hi = re.search(r'theorem psi_upper \{x : ℝ\} \(hx : (\d+) ≤ x\) :\s*'
                   r'psi x ≤ \((\d+\.\d+) : ℝ\) \* x \+ \((\d+\.\d+) : ℝ\)'
                   r' \* \(Real\.\w+ x\) \^ 2 \+ (\d+)', core)
    out['psi_lo_from'] = int(lo.group(1))
    out['psi_lo_A'] = Fraction(lo.group(2))
    out['psi_lo_log'] = int(lo.group(3))
    out['psi_lo_add'] = lo.group(4)
    out['psi_hi_from'] = int(hi.group(1))
    out['psi_hi_c'] = Fraction(hi.group(2))
    out['psi_hi_log'] = hi.group(3)
    out['psi_hi_add'] = int(hi.group(4))
    return out


def tail_finite_bounds():
    """The six bounds of `analytic_finite_bounds` as Lean states them."""
    src = lean_text('AnalyticTailCerts.lean')
    body = re.search(r'theorem analytic_finite_bounds :([\s\S]*?):= by',
                     src).group(1)
    pats = {
        's34_2k': r'S34 2000 ≤ (\d+)',
        's34_10k': r'S34 10000 ≤ (\d+)',
        'f1_d0': r'F1 D0 ≤ (\d+)',
        'f34_d0': r'F34 D0 ≤ (\d+)',
        'tail_2k': r'tail1Fin 2000 D0 ≤ (\d+) / (\d+)',
        'tail_10k': r'tail1Fin 10000 D0 ≤ (\d+) / (\d+)',
    }
    out = {}
    for key, pat in pats.items():
        m = re.search(pat, body)
        out[key] = (Fraction(int(m.group(1)), int(m.group(2)))
                    if m.lastindex == 2 else Fraction(int(m.group(1))))
    blocks = []
    for name in ('pts_2000_10000', 'pts_10000_D0'):
        lst = re.search(r'def %s : List ℕ :=\s*\[(.*?)\]' % name, src,
                        re.S).group(1)
        blocks.append(len(lst.split(',')))
    scan_cut = int(re.search(r'scanBlocksGo (\d+) f1_2k', src).group(1))
    return out, blocks, scan_cut


def tail_values(odd_primes, scan_cut, mid_cut):
    """F1, F34, S34 and tail sums in floating point over the odd primes."""
    f1 = f34 = 1.0
    s34 = 0.0
    v = {'s34_2k': 0.0, 's34_10k': 0.0, 'tail_2k': 0.0, 'tail_10k': 0.0}
    for p in odd_primes:
        f1 *= p / (p - 2.0)
        f34 /= 1.0 - (2.0 / p)**0.75
        s34 += (f34 - 1.0) / p**1.5
        if p <= scan_cut:
            v['s34_2k'] = s34
        if p <= mid_cut:
            v['s34_10k'] = s34
        if p > scan_cut:
            v['tail_2k'] += f1 / (p * p)
        if p > mid_cut:
            v['tail_10k'] += f1 / (p * p)
    v['f1_d0'] = f1
    v['f34_d0'] = f34
    return v


# --------------------------------------------------------------------------
# Lean census
# --------------------------------------------------------------------------

LEAN_TOKEN = re.compile(r'/-|-/|--[^\n]*')


def strip_lean_comments(src):
    out, depth, at = [], 0, 0
    for m in LEAN_TOKEN.finditer(src):
        tok = m.group()
        if depth == 0:
            out.append(src[at:m.start()])
        if tok == '/-':
            depth += 1
        elif tok == '-/' and depth:
            depth -= 1
        at = m.end()
    if depth == 0:
        out.append(src[at:])
    return ''.join(out)


def lean_census():
    receipt = json.loads(lean_text('receipt.json'))
    files = sorted(p for p in SNAP.rglob('*.lean'))
    rel = {p.relative_to(SNAP).as_posix(): p for p in files}
    pinned = receipt['per_file_sha256']
    for name, digest in pinned.items():
        assert sha256_of(rel[name]) == digest, name
    assert sha256_of(LIB / 'axioms.out') == receipt['axioms_stdout_sha256']
    texts = [p.read_text(encoding='utf-8') for p in files]
    lines = sum(t.count('\n') + (not t.endswith('\n')) for t in texts)
    axioms_text = lean_text('axioms.out')
    std = ['propext', 'Classical.choice', 'Quot.sound']
    std_set = set(std)
    parsed_decls = {}
    for m in re.finditer(
        r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        axioms_text,
        re.S,
    ):
        name_d = m.group(1)
        ax_raw = m.group(2)
        ax_list = [a.strip() for a in ax_raw.split(',') if a.strip()] if ax_raw else []
        assert set(ax_list) <= std_set, (name_d, ax_list)
        parsed_decls[name_d] = ax_list
    assert len(parsed_decls) == receipt['declarations_verified'], (
        len(parsed_decls), receipt['declarations_verified'])
    comp = json.loads((SNAP / 'comparator.json').read_text(encoding='utf-8'))
    assert sorted(comp['permitted_axioms']) == sorted(std)
    names = comp['theorem_names']
    assert all(n in parsed_decls for n in names)
    challenge = strip_lean_comments(
        (SNAP / 'Challenge.lean').read_text(encoding='utf-8'))
    assert len(re.findall(r':= by sorry', challenge)) == len(names)
    proofs = [t for p, t in zip(files, texts) if p.name != 'Challenge.lean']
    code = strip_lean_comments('\n'.join(proofs))
    audit = receipt['kernel_audit']
    assert audit['ok'] is True and receipt['status'] == 'PASS'
    sanity = receipt['sanity']
    assert sanity['ok'] is True and not sanity['errors']
    sanity_src = len(re.findall(r'^theorem ', lean_text('Sanity.lean'), re.M))
    assert sanity_src == len(sanity['theorems'])
    return dict(
        files=len(files), lines=lines, pinned=len(pinned),
        decls=len(parsed_decls), frozen=len(names),
        verified=receipt['declarations_verified'], axioms=len(std),
        sanity=len(sanity['theorems']),
        nonvacuous=sanity['nonvacuous_witnesses'],
        positive=sanity['positive_tests'], negative=sanity['negative_tests'],
        comparator=audit['spec_comparator_checked'],
        mismatches=len(audit['spec_mismatches']),
        sorry=len(re.findall(r'\bsorry\b', code)),
        native=len(re.findall(r'native_decide', code)),
        kernel_decides=len(re.findall(r'decide \+kernel', code)))


# --------------------------------------------------------------------------
# Section 1 Python box
# --------------------------------------------------------------------------


def run_python_box():
    """The Section 1 Python box, line for line, wrapped in a function.

    Only the two counters are added: all pairs, and the pairs on which the
    box tests the clique S(n, k). The box asserts on any failure.
    """
    import math
    def omega(m):
        c, d = 0, 2
        while d * d <= m:
            while m % d == 0:
                c, m = c + 1, m // d
            d += 1
        return c + (m > 1)
    def pi(u):
        return sum(omega(x) == 1 for x in range(2, u + 1))
    def check(n, k):
        adj = {x: {y for y in range(1, n + 1)
                   if y != x and omega(math.gcd(x, y)) == k}
               for x in range(1, n + 1)}
        need = pi(n >> k) + 1
        if n >= 2 << k:  # the scaled prime clique S(n, k)
            S = [1 << k] + [p << k for p in range(2, (n >> k) + 1)
                            if omega(p) == 1]
            assert len(S) == need
            assert all(y in adj[x] for x in S for y in S if x != y)
        col = {}
        def dfs(order):
            if not order:
                return True
            v, rest = order[0], order[1:]
            used = {col[u] for u in adj[v] if u in col}
            for c in range(need):
                if c not in used:
                    col[v] = c
                    if dfs(rest):
                        return True
                    del col[v]
            return False
        assert dfs(sorted(adj, key=lambda v: -len(adj[v])))
    N_MAX, K_MAX = 30, 4
    checked = cliques = 0
    for n in range(1, N_MAX + 1):
        for k in range(K_MAX + 1):
            check(n, k)
            checked += 1
            cliques += n >= 2 << k
    return checked, cliques


# --------------------------------------------------------------------------
# Main
# --------------------------------------------------------------------------


def main():
    e = Emitter()

    # ---- Lean census (pinned to the receipt) ----
    lc = lean_census()
    e.check('lean_zero_sorry', lc['sorry'] == 0)
    e.check('lean_zero_native_decide', lc['native'] == 0)
    e.check('lean_decls_verified', lc['decls'] == lc['verified'])
    e.emit('lean_files', lc['files'], note='Lean source files in the bundle')
    e.emit('lean_lines', lc['lines'], note='Lines across all Lean files')
    e.emit('lean_pinned', lc['pinned'],
           note='Files whose SHA-256 matches the kernel receipt')
    e.emit('lean_decls', lc['decls'], note='Audited declarations in axioms.out')
    e.emit('lean_axioms', lc['axioms'], note='Standard axioms')
    e.emit('lean_sanity', lc['sanity'], note='Sanity.lean theorems')
    e.emit('lean_nonvacuous', lc['nonvacuous'],
           note='Hypothesis-satisfiability witnesses')
    e.emit('lean_positive', lc['positive'], note='Positive definition tests')
    e.emit('lean_negative', lc['negative'], note='Negative definition tests')
    e.emit('lean_comparator', lc['comparator'],
           note='Comparator items checked against Challenge.lean')
    e.emit('lean_mismatches', lc['mismatches'], note='Comparator mismatches')
    e.emit_ratio('lean_frozen_ratio', lc['frozen'], lc['frozen'], sep='/',
                 note='Frozen theorems kernel-checked')
    e.emit('lean_sorry', lc['sorry'], note='sorry occurrences in proofs')

    # ---- primes ----
    d0 = int(re.search(r'def D0 : ℕ := (\d+)',
                       lean_text('PrimeSieve.lean')).group(1))
    d0_exp = d0.bit_length() - 1
    e.check('d0_power_of_two', d0 == 1 << d0_exp)
    big = d0 << 5
    isp = sieve(big)
    PI = list(accumulate(isp[:d0 + 1]))
    odd_primes_d0 = [p for p in range(3, d0 + 1) if isp[p]]
    root = math.isqrt(d0)
    sieve_set = [p for p in odd_primes_d0 if p <= root]
    sieve_max = max(sieve_set)
    m_ps = re.search(r'sieving over the (\d+) odd primes `≤ (\d+)`',
                     lean_text('PrimeSieve.lean'))
    e.check('sieve_prime_count_matches_lean',
            int(m_ps.group(1)) == len(sieve_set)
            and int(m_ps.group(2)) == sieve_max)
    e.emit('d0', d0, note='D0 from PrimeSieve.lean')
    e.emit('d0_exp', d0_exp, note='D0 = 2^d0_exp')
    e.emit('pi_d0', PI[d0], note='pi(D0)')
    e.emit('sieve_odd_primes', len(sieve_set), note='Odd primes <= sqrt D0')
    e.emit('sieve_max_prime', sieve_max, note='Largest odd prime <= sqrt D0')
    e.emit('sqrt_d0_ceil', root + 1, note='isqrt(D0) + 1')

    # ---- exact chromatic grid (formula-free) ----
    grid_n, grid_k = 64, 6
    pairs = mism = 0
    rows = {}
    edges_total = 0
    for n in range(1, grid_n + 1):
        for k in range(grid_k + 1):
            chi, edges = exact_chi(n, k)
            edges_total += edges
            pairs += 1
            if chi != PI[n >> k] + 1:
                mism += 1
            rows[(n, k)] = chi
    e.check('grid_matches_formula', mism == 0)
    e.emit('grid_n', grid_n, note='input_param: largest n in exact grid')
    e.emit('grid_k', grid_k, note='input_param: largest k in exact grid')
    e.emit('grid_pairs', pairs, note='(n, k) pairs solved exactly')
    e.emit('grid_mismatches', mism, note='Mismatches with the closed form')
    e.emit('grid_edges', edges_total, note='Edges across all grid graphs')
    cols_n = sorted({grid_n // 8, grid_n // 4, grid_n // 2,
                     3 * grid_n // 4, grid_n})
    hdr = ' & '.join('$n = %d$' % n for n in cols_n)
    body = ['$k$ & ' + hdr + r' \\', r'\midrule']
    for k in range(grid_k + 1):
        cells = ' & '.join(str(rows[(n, k)]) for n in cols_n)
        body.append('%d & %s \\\\' % (k, cells))
    e.emit_table('grid_table', '\n'.join(body))
    e.emit('grid_cols', len(cols_n), note='Columns of the printed grid table')
    e.emit('grid_chi_max', rows[(grid_n, 0)], note='chi(G(grid_n, 0))')

    # ---- Python box (Section 1), executed on import ----
    box_pairs, box_cliques = run_python_box()
    e.check('python_box_runs', box_pairs > 0)
    e.emit('box_pairs', box_pairs, note='Pairs coloured by the box')
    e.emit('box_clique_pairs', box_cliques,
           note='Pairs with 2 * 2^k <= n, on which the box tests S(n, k)')

    # ---- Section 6: omega (distinct primes) in place of Omega, k = 1 ----
    dp_n = 8
    dp_clique, dp_formula = distinct_prime_clique(dp_n, 1), PI[dp_n // 2] + 1
    e.check('distinct_primes_formula_fails', dp_clique > dp_formula)
    e.emit('dp_n', dp_n, note='input_param: n of the distinct-prime example')
    e.emit('dp_clique', dp_clique, note='Clique number at k = 1')
    e.emit('dp_formula', dp_formula, note='pi(floor(n / 2)) + 1')

    # ---- Regime 2 plateau certificates ----
    pi_of = lambda u: PI[u]  # noqa: E731
    brute_limit = 1024
    certs = plateau_certs(isp, pi_of, brute_limit)
    qs = [c['q'] for c in certs]
    ks = [c['K'] for c in certs]
    sizes = [c['size'] for c in certs]
    k_max = max(ks)
    e.check('plateau_first_prime', qs[0] == 3)
    e.emit('plat_n', len(certs), note='Plateau certificates')
    e.emit('plat_qmin', qs[0], note='Smallest plateau prime')
    e.emit('plat_qmax', qs[-1], note='Largest plateau prime = R2 bound')
    e.emit('plat_kmax', k_max, note='max K_q')
    e.emit('plat_kmax_q', [q for q, k in zip(qs, ks) if k == k_max][0],
           note='prime attaining max K_q')
    e.emit('plat_kmax_qs',
           ', '.join(str(q) for q, k in zip(qs, ks) if k == k_max),
           note='all primes attaining max K_q')
    e.emit('plat_k_qmax', ks[-1], note='K_q at the largest plateau prime')
    e.check('plat_kmax_at_qmax', ks[-1] == k_max)
    e.emit('plat_size_max', max(sizes), note='max nonisolated count')
    e.check('plat_size_max_at_qmax', sizes[-1] == max(sizes))
    e.emit('plat_size_sum', sum(sizes), note='total nonisolated vertices')
    e.emit('plat_brute', sum(c['brute'] for c in certs),
           note='Certificates whose vertex set was brute-forced')
    e.emit('plat_brute_limit', brute_limit,
           note='input_param: brute-force order limit')
    e.emit('plat_nmax', max(c['N'] for c in certs),
           note='largest plateau order 2^K q - 1')
    e.emit('plat_palette_max', max(c['palette'] for c in certs),
           note='largest plateau palette pi(q - 1) + 1')
    e.emit('pi_plat_qmax', PI[qs[-1]], note='pi(211)')

    # ---- Regime 3 nested Hall checks ----
    cuts = nc_cuts()
    pairs_nc = nc_pairs()
    odd_small = [p for p in range(3, 256) if isp[p]]
    surpluses, node_counts = [], []
    for X, Y in pairs_nc:
        s, nn = nc_check(X, Y, cuts, PI, odd_small)
        surpluses.append(s)
        node_counts.append(nn)
    e.check('nc_all_pass', min(surpluses) >= 0)
    e.check('nc_starts_at_plateau_bound', pairs_nc[0][0] == qs[-1])
    nc_lo, nc_hi = pairs_nc[0][0], pairs_nc[-1][1]
    e.emit('nc_n', len(pairs_nc), note='Nested intervals')
    e.emit('nc_cuts', len(cuts), note='Cut ratios')
    e.emit('nc_hi', nc_hi, note='Top of Regime 3')
    e.emit('nc_hi_exp', nc_hi.bit_length() - 1, note='nc_hi = 2^nc_hi_exp')
    e.check('nc_hi_power_of_two', nc_hi == 1 << (nc_hi.bit_length() - 1))
    e.emit('pi_nc_hi', PI[nc_hi], note='pi(8192)')
    e.emit('pi_nc_last_lo', PI[pairs_nc[-1][0]], note='pi(X) of the last interval')
    e.emit('nc_surplus_min', min(surpluses), note='Minimum Hall surplus')
    e.emit('nc_surplus_max', max(surpluses), note='Maximum Hall surplus')
    e.emit('nc_nodes_total', sum(node_counts), note='Multiset nodes visited')
    pts = [X for X, _ in pairs_nc] + [nc_hi]
    e.emit('nc_endpoints_1', ', '.join(str(x) for x in pts[:10]),
           note='Interval endpoints (row 1)')
    e.emit('nc_endpoints_2', ', '.join(str(x) for x in pts[10:]),
           note='Interval endpoints (row 2)')
    cut_tex = ',\\; '.join(
        ('\\frac{%d}{%d}' % (a, b)) if b != 1 else str(a) for a, b in cuts)
    e.emit('nc_cut_list', ', '.join('%d/%d' % c for c in cuts), tex=cut_tex,
           note='Cut ratios')
    stretch = [Fraction(Y, X) for X, Y in pairs_nc]
    full = stretch[:-1]
    i_max = max(range(len(full)), key=lambda i: full[i])
    e.emit('nc_stretch_first', fixed(stretch[0], 2), note='Y/X of interval 1')
    e.emit('nc_stretch_max', fixed(full[i_max], 2),
           note='Largest Y/X among the first 17 intervals')
    e.emit('nc_stretch_max_lo', pairs_nc[i_max][0], note='X at max stretch')
    e.emit('nc_stretch_max_hi', pairs_nc[i_max][1], note='Y at max stretch')
    e.emit('nc_first_hi', pairs_nc[0][1], note='Y of interval 1')
    e.emit('nc_last_lo', pairs_nc[-1][0], note='X of the last interval')
    e.emit('nc_cut_max', max(a for a, _ in cuts), note='Largest cut ratio')

    # ---- Regime 4 histogram blocks ----
    blocks = hc_blocks()
    scale = hc_scale()
    for g, lo, hi, a_lo, a_hi in blocks:
        e.check('hc_power_table_g%d' % g, check_power_table(g, a_lo, a_hi,
                                                             scale))
    e.check('hc_covers', blocks[0][1] == nc_hi.bit_length() - 1
            and blocks[0][2] >= blocks[1][1] and blocks[1][2] == regime5_ledger()['e48'])
    (g1, lo1, hi1, _, _), (g2, lo2, hi2, _, _) = blocks
    e.emit('hc_n', len(blocks), note='Histogram certificates')
    e.emit('hc_g1', g1, note='Bins per octave, block 1')
    e.emit('hc_g2', g2, note='Bins per octave, block 2')
    e.emit('hc_lo1', lo1, note='log2 start, block 1')
    e.emit('hc_hi1', hi1, note='log2 end, block 1')
    e.emit('hc_lo2', lo2, note='log2 start, block 2')
    e.emit('hc_hi2', hi2, note='log2 end, block 2 = Regime 5 start')
    e.emit('hc_bins1', (hi1 - lo1) * g1, note='Bins, block 1')
    e.emit('hc_bins2', (hi2 - lo2) * g2, note='Bins, block 2')
    e.emit('hc_scale', scale, note='Fixed-point scale of the power tables')
    small_v = small_v_prefixes(odd_small)
    e.emit('small_v_n', len(small_v), note='Heavy prefixes with V < 4')
    sv_tex = ',\\; '.join(
        '\\{' + ', '.join(str(p) for p in q) + '\\}'
        for q in sorted(small_v, key=lambda t: (len(t), t)))
    e.emit('small_v_list', str(sorted(small_v)), tex=sv_tex,
           note='The small prefixes')

    # ---- Chebyshev constants and observed ratios ----
    cc = chebyshev_constants()
    a_lo, a_hi = chebyshev_a()
    e.check('chebyshev_A_matches_lean',
            a_lo - Fraction(1, 10**6) <= cc['A_lean'] <= a_hi)
    e.emit('cheb_A', fixed(a_lo, 7), note='Chebyshev constant A, 7 places')
    e.emit('cheb_A_lean', fixed(cc['A_lean'], 6),
           note='Truncation of A used in Chebyshev.lean')
    e.emit('cheb_A_upper', fixed(Fraction(6, 5) * a_lo, 5),
           note='Chebyshev upper constant 6A/5')
    for key, name in (('cheb_lo_d0', 'pi_lower_524288'),
                      ('cheb_hi_d0', 'pi_upper_524288'),
                      ('cheb_lo_8', 'pi_lower_1e8'),
                      ('cheb_hi_8', 'pi_upper_1e8'),
                      ('cheb_hi_100', 'pi_upper_exp100')):
        e.emit(key, fixed(cc[name], 3), note='Lean constant of ' + name)
    e.check('cheb_lower_below_A', cc['pi_lower_1e8'] < a_lo)
    e.check('psi_lo_is_A', cc['psi_lo_A'] == cc['A_lean'])
    e.check('psi_hi_above_6A5', Fraction(6, 5) * a_hi <= cc['psi_hi_c'])
    e.emit('psi_lo_from', cc['psi_lo_from'], note='psi lower bound from x')
    e.emit('psi_lo_log', cc['psi_lo_log'], note='log coefficient')
    e.emit('psi_lo_add', cc['psi_lo_add'], note='additive constant')
    e.emit('psi_hi_c', fixed(cc['psi_hi_c'], 5), note='psi upper slope')
    e.emit('psi_hi_log', cc['psi_hi_log'], note='log^2 coefficient')
    e.emit('psi_hi_add', cc['psi_hi_add'], note='additive constant')
    # observed pi(x) log x / x on [D0, big] at its extremes
    lo_r, hi_r = 10.0, 0.0
    cnt = PI[d0]
    p = isp.find(1, d0 + 1)
    while p != -1:
        lo_r = min(lo_r, cnt * math.log(p) / p)
        cnt += 1
        hi_r = max(hi_r, cnt * math.log(p) / p)
        p = isp.find(1, p + 1)
    pi_big = cnt
    e.check('cheb_d0_band_holds',
            float(cc['pi_lower_524288']) <= lo_r and hi_r
            <= float(cc['pi_upper_524288']))
    e.emit('ratio_min', '%.4f' % (math.floor(lo_r * 10000) / 10000),
           note='floor of min pi(x) log x / x on [D0, big]')
    e.emit('ratio_max', '%.4f' % (math.ceil(hi_r * 10000) / 10000),
           note='ceil of max pi(x) log x / x on [D0, big]')
    e.emit('big_exp', big.bit_length() - 1, note='big = 2^big_exp')
    e.emit('pi_big', pi_big, note='pi(big)')

    # ---- Regime 5 ledger ----
    led = regime5_ledger()
    e.check('regime5_lower_is_lean', led['pi_lo'] == cc['pi_lower_1e8'])
    for key in ('G', 'C', 'B', 'heavy', 'p23', 'p14', 'log23', 'log14',
                'beta', 'light', 'smallV', 'pi_lo', 'pi_hi'):
        e.emit('r5_' + key, fixed(led[key], 3), note='Regime 5 ' + key)
    e.emit('r5_margin_G', fixed(led['B'] - led['G'], 3),
           note='B - G in units of R/L')
    e.emit('r5_margin_C', fixed(led['B'] - led['C'], 3),
           note='B - C in units of R/L')
    e.emit('r5_hall_small', fixed(led['hall_small'], 3),
           note='small-V Hall sum')
    e.emit('r5_hall_big', fixed(led['hall_big'], 3), note='bulk Hall sum')
    e.emit('r5_light_sum', fixed(led['light_sum'], 3),
           note='light colour sum')
    e.emit('r5_core_sum', fixed(led['core_sum'], 3),
           note='neighbour colour sum for V >= 4')
    e.emit('r5_e48', led['e48'], note='Regime 5 starts at 2^e48')
    e.emit('r5_L0', fixed(led['L0_floor2'], 2), note='48 log 2 rounded down')
    l_cut = re.search(r'have hL_ge : \((\d+\.\d+) : ℝ\) ≤ L',
                      lean_text('AnalyticTail.lean')).group(1)
    e.check('r5_L0_matches_lean', Fraction(l_cut) <= led['L0'])
    e.check('r5_L0_print', fixed(led['L0_floor2'], 2) == l_cut)

    # ---- Regime 5 finite Euler-product certificates ----
    bounds, tb_blocks, scan_cut = tail_finite_bounds()
    mid_cut = int(re.search(r'S34 (\d+) ≤', lean_text(
        'AnalyticTailCerts.lean').split('S34 2000')[1]).group(1))
    vals = tail_values(odd_primes_d0, scan_cut, mid_cut)
    for key, bound in bounds.items():
        e.check('tail_' + key, vals[key] <= float(bound), detail=key)
    e.emit('tail_scan_cut', scan_cut, note='Prime-by-prime scan cutoff')
    e.emit('tail_mid_cut', mid_cut, note='Second cutoff')
    e.emit('tail_scan_primes', sum(1 for p in odd_primes_d0 if p <= scan_cut),
           note='Odd primes in [3, scan_cut]')
    e.emit('tail_blocks', sum(tb_blocks),
           note='Geometric piFast blocks up to D0')
    e.emit('tail_n_bounds', len(bounds), note='Certified finite bounds')
    e.emit('tb_s34_2k', int(bounds['s34_2k']), note='Lean bound')
    e.emit('tb_s34_10k', int(bounds['s34_10k']), note='Lean bound')
    e.emit('tb_f1_d0', int(bounds['f1_d0']), note='Lean bound')
    f34b = int(bounds['f34_d0'])
    mant = f34b
    ex = 0
    while mant % 10 == 0:
        mant //= 10
        ex += 1
    e.emit('tb_f34_d0', f34b, tex='%d \\times 10^{%d}' % (mant, ex),
           note='Lean bound')
    e.emit('tb_tail_2k', str(float(bounds['tail_2k'])), note='Lean bound')
    e.emit('tb_tail_10k', str(float(bounds['tail_10k'])), note='Lean bound')
    e.emit('tv_s34_2k', '%.2f' % vals['s34_2k'], note='computed S34(2000)')
    e.emit('tv_s34_10k', '%.2f' % vals['s34_10k'], note='computed S34(10000)')
    e.emit('tv_f1_d0', '%.2f' % vals['f1_d0'], note='computed F1(D0)')
    e.emit('tv_f34_d0', '%.3g' % vals['f34_d0'],
           tex='%.2f \\times 10^{%d}' % (
               vals['f34_d0'] / 10**math.floor(math.log10(vals['f34_d0'])),
               math.floor(math.log10(vals['f34_d0']))),
           note='computed F34(D0)')
    e.emit('tv_tail_2k', '%.5f' % vals['tail_2k'], note='computed tail')
    e.emit('tv_tail_10k', '%.5f' % vals['tail_10k'], note='computed tail')

    # ---- four-class shares at k = 4 ----
    k4 = 4
    r_lo, r_hi = 8, 128
    n_top = r_hi << k4
    om = [0] * (n_top + 1)
    for i in range(2, n_top + 1):
        if isp[i]:
            pk = i
            while pk <= n_top:
                for m in range(pk, n_top + 1, pk):
                    om[m] += 1
                pk *= i
    shares = []
    for R in range(r_lo, r_hi + 1):
        n = R << k4
        z = sum(1 for x in range(1, n + 1) if om[x] <= k4)
        core = sum(1 for x in range(1, n + 1)
                   if om[x] > k4 and x % (1 << k4) == 0)
        shares.append((Fraction(z, n), Fraction(core, n)))
    z_min = min(s[0] for s in shares)
    e.emit('fc_k', k4, note='input_param: k of the share panel')
    e.emit('fc_r_lo', r_lo, note='input_param: smallest R')
    e.emit('fc_r_hi', r_hi, note='input_param: largest R')
    e.emit('fc_mult', 1 << k4, note='input_param: n = 2^k R')
    e.emit('fc_z_min_pct', math.floor(100 * z_min),
           note='floor of min Z share in percent')

    e.save()


if __name__ == '__main__':
    main()
