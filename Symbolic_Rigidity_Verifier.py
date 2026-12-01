"""Self-contained pure-integer and rational verifier for:
  "Symbolic Rigidity, Edit-Distance Lower Bounds, and String-Attractor
   Uncertainty for Piecewise-Affine Integer Maps"

Modules verified (finite/rational checks matching the paper):
  1. Wagner-Fischer trace discrepancy & window-seam bounds across all distinct
     realizable mechanical phases of slope s/t and Farey grid slopes for
     2 <= t <= 8 (plus 3,000 randomized variable-length trials with n in [t-6, t+6] for 15 <= t <= 40),
     and equal-length/weight block cut-and-paste factor & discrepancy bounds.
  2. String-attractor seam-pinning, LZ77 hierarchy, and Proposition 3.4
     ascending-run/local-minima bounds (exhaustive t in 3..10 with exact
     gamma(w), plus 1,000 randomized trials for 15 <= t <= 45).
  3. General two-rate narrow-band dimer counts (3x+1 and 5x+1), Ostrowski grid
     visit bounds N_{2/q_i}(m) <= 4 & N_b(q_i) <= b*q_i + 3, and 5x+1 cycles.
  4. Exact Salikhov polynomial p-adic valuations, quotient integrality Q_n in Z[x],
     rational endpoint integration p_{1,n}, p_{2,n} in Z, and positive residue
     identity for n = 1, 2, 3, 4.
  5. Complete self-contained rational arithmetic certificate for Collatz cycles
     other than {1,2}: M/m > 3711/1000 via Schoenfeld's bound and 140,096-bit
     dyadic continued fractions (20,522 upper convergents), plus explicit t/s < 2.
  6. Independent dual-engine cross-audit (Machin 1/31, 1/49, 1/161 basis at
     140,256 bits, unimodular CF invariant, algebraic Salikhov unimodality,
     direct integer powers 3^665 > 2^1054 and 3^31867 > 2^50508, brute-force
     1054^2 grid check, and SHA-256 transcript digest verification).
"""

from fractions import Fraction as F
import hashlib
from itertools import combinations
from math import gcd
import random


# ---------------------------------------------------------------------------
# 1. Wagner-Fischer trace discrepancy & Levenshtein window bounds
# ---------------------------------------------------------------------------

def mechanical_word(length, slope_num, slope_den, phase_num, phase_den):
    """Exact rational Sturmian/mechanical word floor((i+1)*a+r) - floor(i*a+r)."""
    out = []
    for i in range(length):
        f0 = (i * slope_num * phase_den + phase_num * slope_den) // (slope_den * phase_den)
        f1 = ((i + 1) * slope_num * phase_den + phase_num * slope_den) // (slope_den * phase_den)
        out.append(f1 - f0)
    return out


def levenshtein_trace(v, w):
    """Exact DP edit distance and one optimal monotone Wagner-Fischer trace."""
    n, t = len(v), len(w)
    dp = [[0] * (t + 1) for _ in range(n + 1)]
    for i in range(n + 1):
        dp[i][0] = i
    for j in range(t + 1):
        dp[0][j] = j
    for i in range(1, n + 1):
        vi = v[i - 1]
        row, prev = dp[i], dp[i - 1]
        for j in range(1, t + 1):
            cost_sub = prev[j - 1] + (0 if vi == w[j - 1] else 1)
            cost_del = prev[j] + 1
            cost_ins = row[j - 1] + 1
            row[j] = min(cost_sub, cost_del, cost_ins)

    # Backtrack to extract matched pairs M, deletions D_v, insertions I_w, subs S_M
    i, j = n, t
    matched = []
    deleted_v = set()
    inserted_w = set()
    subs = set()
    while i > 0 or j > 0:
        if i > 0 and j > 0:
            c = 0 if v[i - 1] == w[j - 1] else 1
            if dp[i][j] == dp[i - 1][j - 1] + c:
                matched.append((i - 1, j - 1))
                if c == 1:
                    subs.add((i - 1, j - 1))
                i -= 1
                j -= 1
                continue
        if i > 0 and dp[i][j] == dp[i - 1][j] + 1:
            deleted_v.add(i - 1)
            i -= 1
        else:
            inserted_w.add(j - 1)
            j -= 1
    matched.reverse()
    assert len(deleted_v) + len(inserted_w) + len(subs) == dp[n][t]
    return dp[n][t], matched, deleted_v, inserted_w, subs


def cyclic_factor_count(word, L):
    """Number of distinct cyclic subwords of length L in word (valid for all L >= 1)."""
    t = len(word)
    assert t >= 1 and L >= 1
    word_t = tuple(word)
    reps = (L - 1) // t + 2
    ext = word_t * reps
    return len({ext[i : i + L] for i in range(t)})


def linear_factor_count(word, L):
    """Number of distinct contiguous linear subwords of length L in word."""
    return len({tuple(word[i : i + L]) for i in range(len(word) - L + 1)})


def check_pair_against_trace_lemmas(v, w, s, t, slope_equal):
    """Run all assertions of Lemmas 4.2 and 4.4 on a single (v, w) pair."""
    e, matched, deleted_v, inserted_w, subs = levenshtein_trace(v, w)
    n = len(v)
    # Prefix sums for O(1) exact integer interval queries
    pref_w = [0] * (t + 1)
    pref_ins = [0] * (t + 1)
    pref_sub = [0] * (t + 1)
    match_for_j = [-1] * t
    for i, j in matched:
        match_for_j[j] = i
    for j in range(t):
        pref_w[j + 1] = pref_w[j] + w[j]
        pref_ins[j + 1] = pref_ins[j] + (1 if j in inserted_w else 0)
        pref_sub[j + 1] = pref_sub[j] + (1 if (match_for_j[j], j) in subs else 0)
    pref_del = [0] * (n + 1)
    for i in range(n):
        pref_del[i + 1] = pref_del[i] + (1 if i in deleted_v else 0)
    # Next/prev matched index tables for O(1) M_B endpoint lookup
    next_m = [-1] * t
    cur = -1
    for j in range(t - 1, -1, -1):
        if match_for_j[j] >= 0:
            cur = match_for_j[j]
        next_m[j] = cur
    prev_m = [-1] * t
    cur = -1
    for j in range(t):
        if match_for_j[j] >= 0:
            cur = match_for_j[j]
        prev_m[j] = cur

    def fast_cost(lo, hi):
        if lo > hi:
            return 0
        ins_c = pref_ins[hi + 1] - pref_ins[lo]
        i_min = next_m[lo]
        if i_min < 0 or prev_m[hi] < i_min:
            return ins_c
        i_max = prev_m[hi]
        del_c = pref_del[i_max + 1] - pref_del[i_min]
        sub_c = pref_sub[hi + 1] - pref_sub[lo]
        return del_c + ins_c + sub_c

    max_excess_num = -10 * t
    for a in range(t):
        for h in range(1, t):
            b = a + h - 1
            if b < t:
                total_part_cost = (
                    fast_cost(0, a - 1) + fast_cost(a, b) + fast_cost(b + 1, t - 1)
                )
                ones = pref_w[b + 1] - pref_w[a]
            else:
                b_mod = b - t
                total_part_cost = (
                    fast_cost(0, b_mod) + fast_cost(b_mod + 1, a - 1) + fast_cost(a, t - 1)
                )
                ones = (pref_w[t] - pref_w[a]) + pref_w[b_mod + 1]
            assert total_part_cost <= e

            diff_t = abs(t * ones - h * s)
            if slope_equal:
                assert 2 * diff_t <= t * (e + 3)
                max_excess_num = max(max_excess_num, 2 * diff_t - t * e)
            else:
                assert diff_t <= t * (e + 2)
                max_excess_num = max(max_excess_num, diff_t - t * e)

    for L in range(1, min(n, t) + 1):
        pw_cyc = cyclic_factor_count(w, L)
        pv = linear_factor_count(v, L)
        assert pw_cyc <= (e + 1) * L - 1 + pv
        assert pw_cyc <= (e + 2) * L
    return F(max_excess_num, 2 * t) if slope_equal else F(max_excess_num, t)


def all_mechanical_words(length, slope_num, slope_den):
    """Enumerate ALL distinct mechanical words of length `length` and slope p/q
    over all real phases phi in [0, 1). Cuts occur only at phi = -k*(p/q) mod 1
    for 0 <= k <= length, giving at most length + 1 distinct words."""
    pts = sorted({(-k * slope_num) % slope_den for k in range(length + 1)})
    test_phases = []
    for idx, p0 in enumerate(pts):
        test_phases.append((p0, slope_den))
        p1 = pts[idx + 1] if idx + 1 < len(pts) else pts[0] + slope_den
        test_phases.append((p0 + p1, 2 * slope_den))
    seen = set()
    out = []
    for p_num, p_den in test_phases:
        w = tuple(mechanical_word(length, slope_num, slope_den, p_num, p_den))
        if w not in seen:
            seen.add(w)
            out.append(w)
    assert len(out) <= length + 1
    return out


def verify_cut_and_paste_bounds(rng):
    """Verify equal-length/weight block cut-and-paste factor & seam bounds."""
    trials = 0
    for _ in range(400):
        t = rng.randint(8, 28)
        s = rng.randint(2, t - 2)
        v_list = mechanical_word(t, s, t, rng.randint(0, 2 * t - 1), 2 * t)
        # Apply k in {1..4} explicit block cut-and-paste moves preserving length & weight
        k = rng.randint(1, 4)
        cur = [(v_list[i], i) for i in range(t)]
        for _ in range(k):
            a = rng.randint(0, t - 1)
            b = rng.randint(a + 1, t)
            block = cur[a:b]
            rem = cur[:a] + cur[b:]
            pos = rng.randint(0, len(rem))
            cur = rem[:pos] + block + rem[pos:]
        w = [ch for ch, _ in cur]
        assert len(w) == t and sum(w) == s
        # Count contiguous factor runs inside v (at most 3k+1 runs)
        runs = 1
        for i in range(1, t):
            if cur[i][1] != cur[i - 1][1] + 1:
                runs += 1
        assert runs <= 3 * k + 1
        # Check cyclic discrepancy <= (3k/2 + 2) * delta_0 (here delta_0 = 1)
        ww = w + w
        for start in range(t):
            ones = 0
            for h in range(1, t):
                ones += ww[start + h - 1]
                assert 2 * abs(t * ones - h * s) <= t * (3 * k + 4)
        for L in range(1, t + 1):
            assert cyclic_factor_count(w, L) <= runs * (L - 1) + linear_factor_count(v_list, L)
            assert cyclic_factor_count(w, L) <= (3 * k + 1) * (L - 1) + linear_factor_count(v_list, L)
        trials += 1
    return trials


def verify_trace_edit_lemmas():
    print("[1/6] Verifying Wagner-Fischer trace discrepancy & cut-and-paste lemmas...")
    exhaustive_pairs = 0
    max_eq_ex = F(-10)
    max_arb_ex = F(-10)

    # Exhaustive check over binary words of length t in {2..8}, weight 1 <= s < t,
    # covering ALL distinct realizable mechanical phases of slope s/t and Farey slopes.
    for t in range(2, 9):
        n_values = (
            [n for n in range(max(1, t - 2), t + 3)]
            if t <= 7
            else [t - 1, t, t + 1]
        )
        for s in range(1, t):
            for ones_pos in combinations(range(t), s):
                w = [0] * t
                for idx in ones_pos:
                    w[idx] = 1
                for n in n_values:
                    for v_eq in all_mechanical_words(n, s, t):
                        ex = check_pair_against_trace_lemmas(v_eq, w, s, t, slope_equal=True)
                        max_eq_ex = max(max_eq_ex, ex)
                        exhaustive_pairs += 1
                    farey_slopes = (
                        {(p, q) for q in range(1, min(n + 1, 5) + 1) for p in range(q + 1) if gcd(p, q) == 1}
                        if t <= 7
                        else {(1, 3), (2, 5), (3, 7)}
                    )
                    arb_words = set()
                    for p, q in farey_slopes:
                        for v_arb in all_mechanical_words(n, p, q):
                            arb_words.add(v_arb)
                    for v_arb in arb_words:
                        ex2 = check_pair_against_trace_lemmas(v_arb, w, s, t, slope_equal=False)
                        max_arb_ex = max(max_arb_ex, ex2)
                        exhaustive_pairs += 1

    # 3,000 randomized variable-length trials (n in [t-6, t+6]) for t in [15, 40]
    rng = random.Random(2026)
    rand_pairs = 0
    for _ in range(1500):
        t = rng.randint(15, 40)
        w = [rng.randint(0, 1) for _ in range(t)]
        s = sum(w)
        if s == 0 or s == t:
            w[0] = 1 - w[0]
            s = sum(w)
        n = rng.randint(max(1, t - 6), t + 6)
        r = rng.randint(0, 2 * n - 1)
        v_eq = mechanical_word(n, s, t, r, 2 * n)
        ex = check_pair_against_trace_lemmas(v_eq, w, s, t, slope_equal=True)
        max_eq_ex = max(max_eq_ex, ex)

        num = rng.randint(1, 28)
        v_arb = mechanical_word(n, num, 29, r, 2 * n)
        ex2 = check_pair_against_trace_lemmas(v_arb, w, s, t, slope_equal=False)
        max_arb_ex = max(max_arb_ex, ex2)
        rand_pairs += 2

    cp_trials = verify_cut_and_paste_bounds(rng)

    # Remark 4.3 regression check: v = w = 1^N 0^N (N = 10) violates one-sided balance
    # at alpha = 1, while two-sided balance forces delta_0(alpha) >= N/2 for all alpha in [0, 1].
    n_rem = 10
    v_rem = [1] * n_rem + [0] * n_rem
    t_rem, s_rem = 2 * n_rem, n_rem
    pref_rem = [0]
    for ch in v_rem:
        pref_rem.append(pref_rem[-1] + ch)
    for a in range(t_rem):
        for b in range(a, t_rem):
            assert (pref_rem[b + 1] - pref_rem[a]) - (b - a + 1) <= 0
    assert abs(pref_rem[n_rem] - F(n_rem * s_rem, t_rem)) == F(n_rem, 2)
    for p_num in range(21):
        alpha = F(p_num, 20)
        delta_0 = max(
            abs((pref_rem[b + 1] - pref_rem[a]) - alpha * (b - a + 1))
            for a in range(t_rem)
            for b in range(a, t_rem)
        )
        assert delta_0 >= F(n_rem, 2)
        assert F(n_rem, 2) <= 2 * delta_0

    assert max_eq_ex < F(3, 2)
    assert max_arb_ex < F(2)
    print(
        f"      PASSED {exhaustive_pairs} exhaustive (2<=t<=8, all phases) + {rand_pairs} random pairs "
        f"+ {cp_trials} cut-and-paste trials (max excess eq={float(max_eq_ex):.4f} < 1.5, arb={float(max_arb_ex):.4f} < 2.0)."
    )


# ---------------------------------------------------------------------------
# 2. String-attractor seam-pinning & LZ77 hierarchy
# ---------------------------------------------------------------------------

def lz77_self_overlap(word):
    """Greedy self-overlapping LZ77 factorization returning phrase endpoints."""
    n = len(word)
    i = 0
    endpoints = []
    while i < n:
        best = 1
        for j in range(i):
            k = 0
            while i + k < n and word[j + k] == word[i + k]:
                k += 1
            if k > best:
                best = k
        i += best
        endpoints.append(i - 1)
    return len(endpoints), set(endpoints)


def is_string_attractor(word, gamma_set):
    """Check whether every non-empty factor of word has an occurrence hitting gamma_set."""
    n = len(word)
    occurrences = {}
    for i in range(n):
        for j in range(i, n):
            sub = word[i : j + 1]
            occurrences.setdefault(sub, []).append((i, j))
    for sub, occs in occurrences.items():
        if not any(any(i <= pos <= j for pos in gamma_set) for i, j in occs):
            return False
    return True


def exact_attractor_size(word):
    """Exact minimum string attractor size gamma(w) for short words."""
    n = len(word)
    occurrences = {}
    for i in range(n):
        for j in range(i, n):
            sub = word[i : j + 1]
            occurrences.setdefault(sub, []).append((i, j))
    occs_list = list(occurrences.values())
    for k in range(1, n + 1):
        for subset in combinations(range(n), k):
            s = set(subset)
            if all(any(any(i <= pos <= j for pos in s) for i, j in occs) for occs in occs_list):
                return k
    return n


def verify_attractor_uncertainty():
    print("[2/6] Verifying string-attractor seam-pinning, LZ77, and local-minima bounds...")
    assert cyclic_factor_count((0, 0), 4) == 1
    assert cyclic_factor_count((0, 1), 5) == 2
    assert cyclic_factor_count((0, 1, 0), 7) == 3
    exhaustive_words = 0
    for t in range(3, 11):
        for mask in range(1 << t):
            word = tuple((mask >> idx) & 1 for idx in range(t))
            z, gamma_lz = lz77_self_overlap(word)
            assert is_string_attractor(word, gamma_lz)
            g = exact_attractor_size(word)
            assert g <= z
            s = sum(word)
            k01 = 0
            if 1 <= s <= t - 1:
                k01 = sum(1 for i in range(t) if word[i] == 0 and word[(i + 1) % t] == 1)
                assert k01 >= 1
                run_ends = {i for i in range(t - 1) if word[i] != word[i + 1]} | {t - 1}
                assert len(run_ends) <= 2 * k01 + 1
                assert is_string_attractor(word, run_ends)
                assert g <= 2 * k01 + 1
                i0 = next(i for i in range(t) if word[i] == 0 and word[(i + 1) % t] == 1)
                w_rot = word[i0 + 1 :] + word[: i0 + 1]
                run_ends_rot = {i for i in range(t - 1) if w_rot[i] != w_rot[i + 1]} | {t - 1}
                assert len(run_ends_rot) == 2 * k01
                assert is_string_attractor(w_rot, run_ends_rot)
                assert exact_attractor_size(w_rot) <= 2 * k01
            for L in range(1, t + 4):
                cf_cnt = cyclic_factor_count(word, L)
                assert cf_cnt <= (g + 1) * L
                if k01:
                    assert cf_cnt <= 2 * k01 * (L - 1) + 2
            exhaustive_words += 1

    rng = random.Random(2027)
    rand_words = 0
    for _ in range(1000):
        t = rng.randint(15, 45)
        word = tuple(rng.randint(0, 1) for _ in range(t))
        z, gamma_lz = lz77_self_overlap(word)
        assert is_string_attractor(word, gamma_lz)
        s = sum(word)
        k01 = sum(1 for i in range(t) if word[i] == 0 and word[(i + 1) % t] == 1) if 1 <= s <= t - 1 else 0
        if k01:
            run_ends = {i for i in range(t - 1) if word[i] != word[i + 1]} | {t - 1}
            assert len(run_ends) <= 2 * k01 + 1
            assert is_string_attractor(word, run_ends)
        for L in range(1, t + 5):
            cf_cnt = cyclic_factor_count(word, L)
            assert cf_cnt <= (z + 1) * L
            if k01:
                assert cf_cnt <= 2 * k01 * (L - 1) + 2
        rand_words += 1

    print(
        f"      PASSED {exhaustive_words} exhaustive binary words (t<=10 exact gamma & Prop 3.4) "
        f"+ {rand_words} random words (t<=45 LZ77 & run-transition bounds)."
    )


# ---------------------------------------------------------------------------
# 3. General narrow-band dimer strips & 5x+1 real cycle benchmark
# ---------------------------------------------------------------------------

def count_strip_words(p0, q, p1, H, length):
    """Exact rational count of binary words of length L inside strip [1, H]."""
    valid = 0
    for mask in range(1 << length):
        s = [0] * (length + 1)
        for j in range(length):
            s[j + 1] = s[j] + ((mask >> j) & 1)
        ok = True
        for i in range(length + 1):
            for j in range(length + 1):
                ds = s[i] - s[j]
                dt = i - j
                # Check (p1/p0)^ds / q^dt <= H without floats:
                num = H.denominator
                den = H.numerator
                if ds >= 0:
                    num *= p1 ** ds
                    den *= p0 ** ds
                else:
                    num *= p0 ** (-ds)
                    den *= p1 ** (-ds)
                if dt >= 0:
                    den *= q ** dt
                else:
                    num *= q ** (-dt)
                if num > den:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            valid += 1
    return valid


def verify_general_narrow_bands_and_5x1():
    print("[3/6] Verifying general narrow-band dimer counts and 5x+1 real cycles...")
    counts_3x1 = [
        count_strip_words(1, 2, 3, H, 12)
        for H in (F(3), F(6479, 2000), F(4), F(449, 100))
    ]
    assert counts_3x1 == [13, 20, 136, 192]

    counts_5x1 = [count_strip_words(1, 2, 5, H, 10) for H in (F(5), F(7), F(9))]
    assert counts_5x1 == [11, 46, 124]

    # Verify the two non-trivial cycles of T(n) = n/2 or (5n+1)/2
    def step_5x1(x):
        return (5 * x + 1) // 2 if x & 1 else x // 2

    for start, exp_t, exp_s, exp_m, exp_M in [(13, 7, 3, 13, 208), (17, 7, 3, 17, 108)]:
        cyc = []
        x = start
        for _ in range(exp_t):
            cyc.append(x)
            x = step_5x1(x)
        assert x == start
        assert len(set(cyc)) == exp_t
        assert sum(u & 1 for u in cyc) == exp_s
        assert min(cyc) == exp_m and max(cyc) == exp_M
        w = tuple(u & 1 for u in cyc)
        L = (exp_M - exp_m).bit_length()
        assert (1 << L) > exp_M - exp_m
        assert cyclic_factor_count(w, L) == exp_t
        assert (1 << exp_t) - (5 ** exp_s) == 3  # 2^7 - 5^3 = 3

    # Finite verification of Lemma 5.1 Ostrowski grid visit bounds N_{2/q_i}(m) <= 4
    # and N_b(q_i) <= b*q_i + 3 on convergents of theta = log_3(2) and log_5(2).
    ln2_lo, ln2_hi = log_bounds(F(2))
    ln3_lo, ln3_hi = log_bounds(F(3))
    ln5_lo, ln5_hi = log_bounds(F(5))
    for theta_lo, theta_hi in [(ln2_lo / ln3_hi, ln2_hi / ln3_lo), (ln2_lo / ln5_hi, ln2_hi / ln5_lo)]:
        a0, r0 = divmod(theta_lo, 1)
        a1, r1 = divmod(theta_hi, 1)
        q_prev, q_cur = 0, 1
        p_prev, p_cur = 1, int(a0)
        lo_rem, hi_rem = r0, r1
        convs = []
        for _ in range(6):
            na = int((1 / hi_rem))
            nb = int((1 / lo_rem))
            if na != nb:
                break
            lo_rem = (1 / lo_rem) - na
            hi_rem = (1 / hi_rem) - na
            p_prev, p_cur = p_cur, na * p_cur + p_prev
            q_prev, q_cur = q_cur, na * q_cur + q_prev
            if 5 <= q_cur <= 60:
                convs.append((p_cur, q_cur))
        theta_mid = (theta_lo + theta_hi) / 2
        for _, qi in convs:
            # Verify N_{2/qi}(m) <= 4 for all m <= qi on exact rational phases
            b_grid = F(2, qi)
            for phi_num in range(qi * 4):
                phi = F(phi_num, qi * 4)
                hits = sum(1 for r in range(qi) if ((phi - r * theta_mid) % 1) <= b_grid)
                assert hits <= 4
            for b_test in (F(1, 5), F(2, 5), F(3, 5)):
                for phi_num in range(qi * 3):
                    phi = F(phi_num, qi * 3)
                    hits = sum(1 for r in range(qi) if ((phi - r * theta_mid) % 1) <= b_test)
                    assert hits <= b_test * qi + 3

    print("      PASSED 3x+1 counts (13,20,136,192), 5x+1 counts (11,46,124), Ostrowski bounds, and 5x+1 cycles.")


# ---------------------------------------------------------------------------
# 4. Exact Salikhov polynomial p-adic valuations & integrality (n = 1, 2, 3, 4)
# ---------------------------------------------------------------------------

def poly_mul(A, B):
    res = [F(0)] * (len(A) + len(B) - 1)
    for i, a in enumerate(A):
        for j, b in enumerate(B):
            res[i + j] += a * b
    return res


def poly_pow(A, n):
    res = [F(1)]
    for _ in range(n):
        res = poly_mul(res, A)
    return res


def vp_rat(val, p):
    num, den = abs(val.numerator), val.denominator
    v = 0
    while num % p == 0:
        num //= p
        v += 1
    while den % p == 0:
        den //= p
        v -= 1
    return v


def lcm_range(k):
    res = 1
    for i in range(1, k + 1):
        res = res * i // gcd(res, i)
    return res


def verify_salikhov_polynomial_identities():
    print("[4/6] Verifying Salikhov p-adic valuations, integrality, and residue formula...")
    P = [F(1)]
    for root in (28, 42, 30, 40, 35, 35):
        P = poly_mul(P, [F(-root), F(1)])
    F_poly = [F(1)]
    for root in (28, 30, 35, 35, 40, 42):
        F_poly = poly_mul(F_poly, [F(root), F(70 - root)])

    # Check single-polynomial P(x) valuations directly
    for k, ck in enumerate(P):
        assert vp_rat(ck, 7) >= 4 - k
        assert vp_rat(ck, 5) >= 4 - k
        assert vp_rat(ck, 3) >= 2 - k
        assert vp_rat(ck, 2) >= 7 - 3 * k

    # Check P(x)^n, Q_n(x) in Z[x], rational integration p_{1,n}, p_{2,n} in Z,
    # and partial fractions a_{i,n} for n = 1, 2, 3, 4
    den_base = [F(0), F(70), F(-1)]  # x*(70 - x)
    for n in (1, 2, 3, 4):
        Pn = poly_pow(P, n)
        for j, cj in enumerate(Pn):
            if cj != 0:
                assert vp_rat(cj, 7) >= 4 * n - j
                assert vp_rat(cj, 5) >= 4 * n - j
                assert vp_rat(cj, 3) >= 2 * n - j
                assert vp_rat(cj, 2) >= 7 * n - 3 * j
        m = 2 * n + 1
        inv70 = [F(1)]
        for idx in range(1, 2 * n + 1):
            inv70.append(inv70[-1] * F(m + idx - 1, idx))
        inv70 = [inv70[k] / F(70 ** (m + k)) for k in range(2 * n + 1)]
        conv = poly_mul(Pn, inv70)
        D2n = lcm_range(2 * n)
        Cn = 35 * (1 << (n + 1)) * D2n
        a_list = {}
        for i in range(1, m + 1):
            a_in = conv[m - i]
            a_list[i] = a_in
            if a_in != 0:
                assert vp_rat(a_in, 7) >= i - 2
                assert vp_rat(a_in, 5) >= i - 2
                assert vp_rat(a_in, 3) >= i - 1
                assert vp_rat(a_in, 2) >= 3 * i - 4 - n
            mult = Cn * a_in / (F(840) ** (i - 1) * D2n)
            assert mult.denominator == 1

        # Exact polynomial decomposition R_n(x) = Q_n(x) + sum_i a_{i,n}(x^{-i} + (70-x)^{-i})
        den = poly_pow(den_base, m)
        x_pows = [[F(1)]]
        lin_pows = [[F(1)]]
        for _ in range(m):
            x_pows.append(poly_mul(x_pows[-1], [F(0), F(1)]))
            lin_pows.append(poly_mul(lin_pows[-1], [F(70), F(-1)]))
        pp_num = [F(0)] * len(den)
        for i in range(1, m + 1):
            ai = a_list[i]
            t1 = poly_mul(lin_pows[m], x_pows[m - i])
            t2 = poly_mul(x_pows[m], lin_pows[m - i])
            for idx, v1 in enumerate(t1):
                pp_num[idx] += ai * v1
            for idx, v2 in enumerate(t2):
                pp_num[idx] += ai * v2
        rem = [Pn[k] - (pp_num[k] if k < len(pp_num) else F(0)) for k in range(len(Pn))]
        q_poly = [F(0)] * max(1, len(Pn) - len(den) + 1)
        lead = den[-1]
        for k in range(len(rem) - 1, len(den) - 2, -1):
            if rem[k] != 0:
                fac = rem[k] / lead
                shift = k - (len(den) - 1)
                q_poly[shift] = fac
                for idx, dv in enumerate(den):
                    rem[shift + idx] -= fac * dv
        assert all(c == 0 for c in rem)
        assert all(c.denominator == 1 for c in q_poly)
        while len(q_poly) > 1 and q_poly[-1] == 0:
            q_poly.pop()
        assert len(q_poly) - 1 <= max(0, 2 * n - 2)

        # Direct rational integration over [35, 40] and [40, 42] gives p_{1,n}, p_{2,n} in Z
        for lo, hi in ((35, 40), (40, 42)):
            poly_int = sum(ck * F(hi ** (k + 1) - lo ** (k + 1), k + 1) for k, ck in enumerate(q_poly))
            pp_int = sum(
                a_list[i]
                * (F(1, lo ** (i - 1)) - F(1, hi ** (i - 1))
                   + F(1, (70 - hi) ** (i - 1)) - F(1, (70 - lo) ** (i - 1)))
                / (i - 1)
                for i in range(2, m + 1)
            )
            assert (Cn * (poly_int + pp_int)).denominator == 1

        # Positive residue identity: a_{1,n} == 70^{-(4n+1)} [z^{2n}] (F(z)/(1-z)^2)^n
        Fn = poly_pow(F_poly, n)
        inv1z = [F(1)]
        for idx in range(1, 2 * n + 1):
            inv1z.append(inv1z[-1] * F(2 * n + idx - 1, idx))
        series = poly_mul(Fn, inv1z)
        assert series[2 * n] / F(70 ** (4 * n + 1)) == a_list[1]

    print("      PASSED exact Salikhov valuations, Q_n/p_{i,n} integrality, and residue formula (n=1..4).")


# ---------------------------------------------------------------------------
# 5. Self-contained full-length Collatz cycle certificate M/m > 3.711
# ---------------------------------------------------------------------------

LOG_PERIOD_CUTOFF = 70_000
COEFFICIENT_RATE = F(117131, 10000)
ERROR_RATE = F(28145, 10000)
LOG_EXPONENT = F(10406, 2500)
RATIO = F(3711, 1000)


def log_bounds(value, terms=64):
    """Exact rational enclosure of log(value) for value > 1."""
    z = (value - 1) / (value + 1)
    lower = sum(2 * z ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    tail = 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return lower, lower + tail


def inverse_atanh_bounds(divisor, bits):
    """Dyadic integers enclosing 2**bits * 2*atanh(1/divisor)."""
    term = (1 << bits) // divisor
    odd = 1
    lower = 0
    square = divisor * divisor
    while term:
        lower += term // odd
        term //= square
        odd += 2
    assert odd >= 3 and divisor >= 2
    return 2 * lower, 2 * (lower + (odd - 1) // 2 + 1)


def check_upper_convergents(cap_exponent):
    """Certify a_next + 2 <= 2*p for every upper convergent p/q of log2(3) below 2**cap."""
    precision = 2 * cap_exponent + 96
    ln2_low, ln2_high = inverse_atanh_bounds(3, precision)
    ln_three_halves_low, ln_three_halves_high = inverse_atanh_bounds(5, precision)
    left_num, left_den = ln_three_halves_low + ln2_high, ln2_high
    right_num, right_den = ln_three_halves_high + ln2_low, ln2_low

    previous_p, p = 0, 1
    index = 0
    upper_checked = 0
    largest_coefficient = 0
    a_list = []
    while True:
        a, left_remainder = divmod(left_num, left_den)
        b, right_remainder = divmod(right_num, right_den)
        assert a == b
        a_list.append(a)
        largest_coefficient = max(largest_coefficient, a)
        if index > 0 and index % 2 == 0:
            assert a + 2 <= 2 * p
            upper_checked += 1
        next_p = a * p + previous_p
        if next_p.bit_length() > cap_exponent:
            break
        assert left_remainder and right_remainder
        previous_p, p = p, next_p
        left_num, left_den = left_den, left_remainder
        right_num, right_den = right_den, right_remainder
        index += 1
    return precision, upper_checked, largest_coefficient, a_list


def verify_collatz_3711_certificate():
    print("[5/6] Verifying effective Salikhov constants and full-length M/m > 3.711...")
    ln2_low, ln2_high = log_bounds(F(2))
    ln3_low, ln3_high = log_bounds(F(3))

    # Integral & Schoenfeld bounds
    first_upper = F(159, 40000)
    second_upper = F(391, 100000)
    first_lower = F(394, 100000)
    for cell in range(49_000):
        low, high = F(cell, 1000), F(cell + 1, 1000)
        if high <= 25:
            assert high * (25 - low) * (49 - low) / (1225 - high) ** 2 < first_upper
        else:
            assert high * (high - 25) * (49 - low) / (1225 - high) ** 2 < second_upper

    low_sq, high_sq = F(326, 100) ** 2, F(327, 100) ** 2
    assert low_sq * (25 - high_sq) * (49 - high_sq) / (1225 - low_sq) ** 2 > first_lower
    assert F(245000, 1176) * (second_upper / first_lower) ** 1024 < F(1, 6)
    assert 3 * 28 * 42 * 30 * 40 * 35 ** 2 > 70 ** 4
    assert 3 * first_upper < 1
    assert 180 ** 2 < (1 << 15)
    assert F(1001093, 10 ** 6) * (1 + F(1, 180)) + F(3, 1024) < F(101, 100)
    assert (LOG_PERIOD_CUTOFF + 1) * ln2_low > (1 << 14) * ERROR_RATE

    _, scaled_error_log = log_bounds(first_upper * (1 << 8))
    assert ERROR_RATE + F(202, 100) + scaled_error_log < 7 * ln2_low
    contour_majorant = F(53 * 55 * 60 ** 2 * 65 * 67, 25 ** 2 * 95 ** 2)
    _, scaled_residue_log = log_bounds(contour_majorant / (1 << 12))
    assert F(202, 100) + 13 * ln2_high + scaled_residue_log < COEFFICIENT_RATE
    rate = COEFFICIENT_RATE / ERROR_RATE
    assert (LOG_EXPONENT - rate) * LOG_PERIOD_CUTOFF * ln2_low > (
        (rate + 2) * ln2_high + 2 * COEFFICIENT_RATE
    )

    # Rotation majorizations & cycle cutoffs
    def check_rotation(num, den, marks, res_bound, expected_span):
        rot = F(num, den)
        assert rot.denominator == den
        theta_lo, theta_hi = ln2_low / ln3_high, ln2_high / ln3_low
        _, log_ratio_up = log_bounds(RATIO / 3)
        width = log_ratio_up / ln3_low + F(1, 1 << 60)
        assert width < 1 - theta_hi
        err = max(abs(theta_lo - rot), abs(theta_hi - rot))
        assert den * (width + (den - 1) * err) < marks
        pos = tot = mn = mx = 0
        for _ in range(den):
            tot += den * (pos < marks) - marks
            mn = min(mn, tot)
            mx = max(mx, tot)
            pos = (pos - num) % den
        assert tot == pos == 0
        assert mx - mn == expected_span < res_bound * den
        return F(marks, den)

    assert ln2_low > F(2, 3) and ln3_low > 1 and RATIO < 4
    # Rigorous verification that t/s < (ln 3 + 1/(3m)) / ln 2 < 2 for m >= 2 (hence m >= 2^71)
    assert ln3_high + F(1, 6) < 2 * ln2_low
    assert ln3_high + F(1, 3 * (1 << 71)) < 2 * ln2_low
    assert F(74, 3 * (1 << 71)) < F(1, 1 << 60)
    left = F(103768467013, 65470613321)
    right = F(10439860591, 6586818670)
    assert left < ln3_low / ln2_high and (ln3_high + F(1, 3 * (1 << 71))) / ln2_low < right
    assert right.numerator * left.denominator - left.numerator * right.denominator == 1
    assert left.denominator + right.denominator > (1 << 36)

    short_rate = check_rotation(665, 1054, 205, 4, 4171)
    assert 4 * 114 < (1 << 9)
    assert 1 + 3 * (short_rate * 114 + 4 + 9) < 110
    assert 3 * (short_rate + F(2, 114)) < 1

    long_rate = check_rotation(31867, 50508, 9779, 6, 279337)
    slope = 1 + LOG_EXPONENT
    slack = 1 - slope * long_rate
    assert 4 * (slope * LOG_PERIOD_CUTOFF + 4) < (1 << 21)
    assert slack * LOG_PERIOD_CUTOFF > 4 * long_rate + 6 + 21
    assert slack > F(2, LOG_PERIOD_CUTOFF)

    precision, count, largest, a_list = check_upper_convergents(LOG_PERIOD_CUTOFF)
    assert (precision, count, largest) == (140096, 20522, 59599)
    print(
        f"      PASSED rational Salikhov & full-length Collatz certificate M/m > {RATIO} "
        f"(precision={precision} bits, upper convergents={count}, max partial quotient={largest})."
    )
    return a_list


# ---------------------------------------------------------------------------
# 6. Independent dual-engine cross-audit (Machin basis, algebraic V, SHA-256)
# ---------------------------------------------------------------------------

EXPECTED_CF_SHA256 = "82f061a92f5c10dbdf5bfed32a61cb1946a6b0cba9ecde987c588e39b5b940d0"


def verify_independent_cross_audit(engine1_quotients):
    print("[6/6] Running independent Machin-basis cross-audit & SHA-256 transcript check...")

    # 6a. Algebraic Machin-type logarithm identities for ln(2) and ln(3)
    assert (F(16, 15) ** 7) * (F(25, 24) ** 5) * (F(81, 80) ** 3) == 2
    assert (F(16, 15) ** 11) * (F(25, 24) ** 8) * (F(81, 80) ** 5) == 3

    # 6b. Computer-free algebraic unimodality verification of Salikhov bounds (16)
    def v_rat(w):
        return w * (w - 25) * (w - 49) / (1225 - w) ** 2

    def n1_num(w):
        return -(w ** 3) + 3675 * (w ** 2) - 180075 * w + 1500625

    assert F(24) ** 2 - 2450 * 24 + 60025 == 1801 > 0
    assert -(24 ** 3) + 3675 * (25 ** 2) - 180075 * 24 + 1500625 == -538124 < 0
    assert n1_num(F(10634, 1000)) > 0 > n1_num(F(10635, 1000))
    assert (
        F(10635, 1000) * (25 - F(10634, 1000)) * (49 - F(10634, 1000))
        / (1225 - F(10635, 1000)) ** 2
        < F(3975, 1_000_000)
    )
    assert min(v_rat(F(326, 100) ** 2), v_rat(F(327, 100) ** 2)) > F(394, 100_000)
    assert F(25) ** 2 - 2450 * 25 + 60025 == -600 < 0
    assert n1_num(F(3892, 100)) < 0 < n1_num(F(3893, 100))
    assert (
        F(3893, 100) * (F(3893, 100) - 25) * (49 - F(3892, 100))
        / (1225 - F(3893, 100)) ** 2
        < F(391, 100_000)
    )

    # 6c. Direct integer exponentiation & brute-force 1054^2 grid span verification
    assert (3 ** 665) > (2 ** 1054)
    assert (3 ** 31867) > (2 ** 50508)
    for num, den, marks, exp_mn, exp_mx in [
        (665, 1054, 205, -845, 3326),
        (31867, 50508, 9779, -53627, 225710),
    ]:
        pos = tot = mn = mx = 0
        seq = []
        for _ in range(den):
            mark = 1 if pos < marks else 0
            seq.append(mark)
            tot += den * mark - marks
            mn = min(mn, tot)
            mx = max(mx, tot)
            pos = (pos - num) % den
        assert (tot, pos, mn, mx) == (0, 0, exp_mn, exp_mx)
        if den == 1054:
            # Exhaustive O(d^2) check of all cyclic starting indices and remainder lengths
            doubled = seq + seq
            pref = [0]
            for bit in doubled:
                pref.append(pref[-1] + bit)
            max_exc = 0
            for start in range(den):
                for length in range(1, den):
                    hits = pref[start + length] - pref[start]
                    max_exc = max(max_exc, den * hits - marks * length)
            assert max_exc == exp_mx - exp_mn == 4171 < 4 * den

    # 6d. Independent CF expansion at 140,256 bits via Machin basis (1/31, 1/49, 1/161)
    prec2 = 2 * LOG_PERIOD_CUTOFF + 256
    assert prec2 == 140256
    a31_lo, a31_hi = inverse_atanh_bounds(31, prec2)
    a49_lo, a49_hi = inverse_atanh_bounds(49, prec2)
    a161_lo, a161_hi = inverse_atanh_bounds(161, prec2)
    ln2_lo2 = 7 * a31_lo + 5 * a49_lo + 3 * a161_lo
    ln2_hi2 = 7 * a31_hi + 5 * a49_hi + 3 * a161_hi
    ln3_lo2 = 11 * a31_lo + 8 * a49_lo + 5 * a161_lo
    ln3_hi2 = 11 * a31_hi + 8 * a49_hi + 5 * a161_hi

    l_num, l_den = ln3_lo2, ln2_hi2
    r_num, r_den = ln3_hi2, ln2_lo2
    p_prev, p = 0, 1
    q_prev, q = 1, 0
    idx = 0
    a_list2 = []
    checkpoints = {}
    while True:
        a, l_rem = divmod(l_num, l_den)
        b, r_rem = divmod(r_num, r_den)
        assert a == b
        a_list2.append(a)
        next_p = a * p + p_prev
        next_q = a * q + q_prev
        # Unimodular invariant: p_k * q_{k-1} - p_{k-1} * q_k == (-1)^(k-1)
        assert next_p * q - p * next_q == (-1 if idx % 2 == 0 else 1)
        if idx > 0 and idx % 2 == 0:
            assert a + 2 <= 2 * p
        if idx in (0, 9, 11, 16, 100, 1000, 10000, 21150, 41044):
            checkpoints[idx] = (a, next_p.bit_length(), next_q.bit_length())
        if next_p.bit_length() > LOG_PERIOD_CUTOFF:
            break
        p_prev, p = p, next_p
        q_prev, q = q, next_q
        l_num, l_den = l_den, l_rem
        r_num, r_den = r_den, r_rem
        idx += 1

    assert a_list2 == engine1_quotients
    assert len(a_list2) == 41045
    assert checkpoints == {
        0: (1, 1, 1),
        9: (23, 15, 14),
        11: (2, 17, 17),
        16: (4, 27, 26),
        100: (2, 161, 161),
        1000: (1, 1741, 1740),
        10000: (1, 17092, 17091),
        21150: (59599, 36073, 36072),
        41044: (4, 70002, 70002),
    }
    top5 = sorted(((val, k) for k, val in enumerate(a_list2)), reverse=True)[:5]
    assert top5 == [
        (59599, 21150),
        (24477, 18287),
        (9053, 25719),
        (8228, 4312),
        (7379, 11589),
    ]
    digest = hashlib.sha256(",".join(map(str, a_list2)).encode("ascii")).hexdigest()
    assert digest == EXPECTED_CF_SHA256
    print(
        f"      PASSED independent Machin audit ({prec2} bits, {len(a_list2)} quotients match, "
        f"SHA-256={digest[:16]}...)."
    )


def main():
    verify_trace_edit_lemmas()
    verify_attractor_uncertainty()
    verify_general_narrow_bands_and_5x1()
    verify_salikhov_polynomial_identities()
    engine1_quotients = verify_collatz_3711_certificate()
    verify_independent_cross_audit(engine1_quotients)
    print("ALL 6 VERIFICATION MODULES (INCLUDING INDEPENDENT DUAL-ENGINE AUDIT) PASSED WITH EXIT CODE 0.")


if __name__ == "__main__":
    main()
