"""Exact rational (zero-float) verification for:
'Attainment of Crouzeix's Scalar and Completely Bounded Constants
on Cornered and Unbounded Convex Domains' by Lluis Eriksson.

AST audit requirement: (0 float literals, 0 float/complex calls, 0 float-module imports).
Uses only Python stdlib exact arithmetic (fractions.Fraction, ast, os).
"""
import ast
import os
from fractions import Fraction


def round_down(x: Fraction, bits: int = 100) -> Fraction:
    """Outward-safe downward rounding of x to a dyadic rational with denominator 2^bits."""
    scale = 1 << bits
    return Fraction((x.numerator * scale) // x.denominator, scale)


def round_up(x: Fraction, bits: int = 100) -> Fraction:
    """Outward-safe upward rounding of x to a dyadic rational with denominator 2^bits."""
    scale = 1 << bits
    q, r = divmod(x.numerator * scale, x.denominator)
    if r != 0:
        q += 1
    return Fraction(q, scale)


def rat_sqrt_bounds(x: Fraction, iters: int = 10, bits: int = 100) -> tuple[Fraction, Fraction]:
    """Rigorous rational enclosure [lo, hi] for sqrt(x) with x > 0."""
    assert x > 0
    num, den = x.numerator, x.denominator
    u_num = 1 << ((num.bit_length() + 1) // 2)
    u_den = 1 << (den.bit_length() // 2)
    hi = Fraction(u_num, max(u_den, 1))
    while hi * hi < x:
        hi = hi * 2
    for _ in range(iters):
        hi = round_up((hi + x / hi) / 2, bits)
    lo = round_down(x / hi, bits)
    assert lo * lo <= x <= hi * hi
    return lo, hi


def pi_bounds() -> tuple[Fraction, Fraction]:
    """Rigorous Machin-formula rational enclosure for pi:
    pi/4 = 4*arctan(1/5) - arctan(1/239).
    Uses alternating series remainder (first omitted term bounds the tail).
    """
    def atan_inv(m: int, terms: int) -> tuple[Fraction, Fraction]:
        assert m >= 2
        s = Fraction(0)
        p = Fraction(1, m)
        inv_m2 = Fraction(1, m * m)
        for k in range(terms):
            term = p / (2 * k + 1)
            if k % 2 == 0:
                s += term
            else:
                s -= term
            p *= inv_m2
        next_term = p / (2 * terms + 1)
        if terms % 2 == 0:
            return s, s + next_term
        else:
            return s - next_term, s

    a5_lo, a5_hi = atan_inv(5, 22)
    a239_lo, a239_hi = atan_inv(239, 10)
    pi_lo = round_down(4 * (4 * a5_lo - a239_hi), 110)
    pi_hi = round_up(4 * (4 * a5_hi - a239_lo), 110)
    assert pi_lo < pi_hi
    return pi_lo, pi_hi


def exp_bounds(x: Fraction, terms: int = 22, bits: int = 100) -> tuple[Fraction, Fraction]:
    """Rigorous rational enclosure for exp(x) for any rational x."""
    k = 1
    while abs(x) * 4 > k:
        k *= 2
    y = x / k
    assert abs(y) <= Fraction(1, 4)
    s = Fraction(1)
    term = Fraction(1)
    for j in range(1, terms):
        term = term * y / j
        s += term
    abs_next = abs(term * y / terms)
    rem = abs_next * 2
    lo = round_down(s - rem, bits)
    hi = round_up(s + rem, bits)
    assert lo > 0
    lo_k, hi_k = Fraction(1), Fraction(1)
    b_lo, b_hi = lo, hi
    n = k
    while n > 0:
        if n & 1:
            lo_k = round_down(lo_k * b_lo, bits)
            hi_k = round_up(hi_k * b_hi, bits)
        b_lo = round_down(b_lo * b_lo, bits)
        b_hi = round_up(b_hi * b_hi, bits)
        n >>= 1
    assert lo_k <= hi_k
    return lo_k, hi_k


def sin_cos_bounds(x: Fraction, terms: int = 14, bits: int = 100) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Rigorous rational enclosure for sin(x) and cos(x) for 0 <= x <= 2."""
    assert 0 <= x <= 2
    s_sin = Fraction(0)
    t_sin = x
    x2 = x * x
    for k in range(terms):
        if k % 2 == 0:
            s_sin += t_sin
        else:
            s_sin -= t_sin
        t_sin = t_sin * x2 / ((2 * k + 2) * (2 * k + 3))
    assert t_sin > 0
    if terms % 2 == 0:
        sin_lo, sin_hi = round_down(s_sin, bits), round_up(s_sin + t_sin, bits)
    else:
        sin_lo, sin_hi = round_down(s_sin - t_sin, bits), round_up(s_sin, bits)

    s_cos = Fraction(0)
    t_cos = Fraction(1)
    for k in range(terms):
        if k % 2 == 0:
            s_cos += t_cos
        else:
            s_cos -= t_cos
        t_cos = t_cos * x2 / ((2 * k + 1) * (2 * k + 2))
    if terms % 2 == 0:
        cos_lo, cos_hi = round_down(s_cos, bits), round_up(s_cos + t_cos, bits)
    else:
        cos_lo, cos_hi = round_down(s_cos - t_cos, bits), round_up(s_cos, bits)
    assert sin_lo <= sin_hi and cos_lo <= cos_hi
    return sin_lo, sin_hi, cos_lo, cos_hi


def sinh_bounds(x: Fraction, bits: int = 100) -> tuple[Fraction, Fraction]:
    """Rigorous enclosure for sinh(x) = (e^x - e^{-x})/2 for x > 0."""
    assert x > 0
    ep_lo, ep_hi = exp_bounds(x, bits=bits)
    em_lo = round_down(Fraction(1, 1) / ep_hi, bits)
    em_hi = round_up(Fraction(1, 1) / ep_lo, bits)
    return round_down((ep_lo - em_hi) / 2, bits), round_up((ep_hi - em_lo) / 2, bits)


def tanh_bounds(x: Fraction, bits: int = 100) -> tuple[Fraction, Fraction]:
    """Rigorous enclosure for tanh(x) = (e^{2x} - 1)/(e^{2x} + 1) for x > 0."""
    assert x > 0
    e2_lo, e2_hi = exp_bounds(2 * x, bits=bits)
    return (
        round_down((e2_lo - 1) / (e2_lo + 1), bits),
        round_up((e2_hi - 1) / (e2_hi + 1), bits),
    )


def psi_real_bounds(t: Fraction, a_lo: Fraction, a_hi: Fraction,
                    pi_lo: Fraction, pi_hi: Fraction) -> tuple[Fraction, Fraction]:
    """Rigorous enclosure for psi_real(t, alpha) over alpha in [a_lo, a_hi], t > 0."""
    assert t > 0 and 0 < a_lo <= a_hi < pi_lo / 2
    u_lo = round_down(pi_lo * t / (4 * a_hi), 100)
    u_hi = round_up(pi_hi * t / (4 * a_lo), 100)
    lam_lo, _ = tanh_bounds(u_lo)
    _, lam_hi = tanh_bounds(u_hi)
    sin_lo, _, _, _ = sin_cos_bounds(a_lo)
    _, sin_hi, _, _ = sin_cos_bounds(a_hi)
    sh_lo, sh_hi = sinh_bounds(t)
    g_lo = round_down(2 * sin_lo * lam_lo / sh_hi, 100)
    g_hi = round_up(2 * sin_hi * lam_hi / sh_lo, 100)
    assert g_lo > 1 - lam_lo * lam_lo
    rad_lo, _ = rat_sqrt_bounds(g_lo * g_lo + 4 * lam_lo * lam_lo)
    _, rad_hi = rat_sqrt_bounds(g_hi * g_hi + 4 * lam_hi * lam_hi)
    return (g_lo + rad_lo) / 2, (g_hi + rad_hi) / 2


def psi_real_interval_t(t_lo: Fraction, t_hi: Fraction, alpha: Fraction,
                        sin_lo: Fraction, sin_hi: Fraction,
                        pi_lo: Fraction, pi_hi: Fraction) -> tuple[Fraction, Fraction]:
    """Rigorous enclosure for psi_real(t, alpha) over t in [t_lo, t_hi] at fixed rational alpha.
    Uses exact monotonicity:
      - lam(t) = tanh(pi*t/(4*alpha)) is strictly increasing in t > 0.
      - g(t) = 2*sin(alpha) * (tanh(c*t)/(c*t)) * (t/sinh(t)) * c is strictly decreasing in t > 0,
        because both tanh(u)/u and t/sinh(t) are strictly decreasing on (0, inf).
    """
    assert 0 < t_lo <= t_hi
    lam_lo, lam_tlo_hi = tanh_bounds(round_down(pi_lo * t_lo / (4 * alpha), 90), bits=90)
    _, lam_tlo_hi = tanh_bounds(round_up(pi_hi * t_lo / (4 * alpha), 90), bits=90)
    lam_thi_lo, _ = tanh_bounds(round_down(pi_lo * t_hi / (4 * alpha), 90), bits=90)
    _, lam_hi = tanh_bounds(round_up(pi_hi * t_hi / (4 * alpha), 90), bits=90)
    sh_tlo_lo, _ = sinh_bounds(t_lo, bits=90)
    _, sh_thi_hi = sinh_bounds(t_hi, bits=90)
    g_hi = round_up(2 * sin_hi * lam_tlo_hi / sh_tlo_lo, 90)
    g_lo = round_down(2 * sin_lo * lam_thi_lo / sh_thi_hi, 90)
    rad_lo, _ = rat_sqrt_bounds(g_lo * g_lo + 4 * lam_lo * lam_lo, iters=8, bits=90)
    _, rad_hi = rat_sqrt_bounds(g_hi * g_hi + 4 * lam_hi * lam_hi, iters=8, bits=90)
    return (g_lo + rad_lo) / 2, (g_hi + rad_hi) / 2


def K_cb_bounds(beta: Fraction) -> tuple[Fraction, Fraction]:
    """Rigorous enclosure for K_cb(beta) = (1 + beta + sqrt(1 + 6*beta + beta^2)) / 2."""
    assert 0 <= beta <= 1
    rad = 1 + 6 * beta + beta * beta
    r_lo, r_hi = rat_sqrt_bounds(rad)
    return (1 + beta + r_lo) / 2, (1 + beta + r_hi) / 2


def check_ast_zero_float(filepath: str) -> tuple[int, int, int]:
    """Verify AST (0, 0, 0): zero float literals, zero float/complex calls, zero float-module imports."""
    with open(filepath, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=filepath)
    float_lits = 0
    float_calls = 0
    float_imports = 0
    banned_mods = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "statistics"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits += 1
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id in {"float", "complex"}:
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_mods:
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_mods:
                float_imports += 1
    return float_lits, float_calls, float_imports


def frac_to_dec(x: Fraction, digits: int = 12) -> str:
    """Exact decimal truncation of non-negative Fraction to `digits` decimal places."""
    assert x >= 0
    scale = 10 ** digits
    scaled = (x.numerator * scale) // x.denominator
    whole, frac = divmod(scaled, scale)
    return f"{whole}.{frac:0{digits}d}"


def main() -> None:
    ast_tuple = check_ast_zero_float(os.path.abspath(__file__))
    assert ast_tuple == (0, 0, 0), f"AST audit failed: {ast_tuple}"
    print(f"AST_AUDIT = {ast_tuple} PASS")

    pi_lo, pi_hi = pi_bounds()
    assert Fraction(314159265358979, 10**14) < pi_lo < pi_hi < Fraction(314159265358980, 10**14)
    print(f"PI in [{frac_to_dec(pi_lo, 14)}, {frac_to_dec(pi_hi, 14)}]")

    # 1. Exact algebraic crossing of K_cb(beta) at alpha = 7*pi/20 (beta = 3/10)
    beta_star = Fraction(3, 10)
    rad_star = 1 + 6 * beta_star + beta_star * beta_star
    assert rad_star == Fraction(289, 100)
    assert Fraction(17, 10) ** 2 == rad_star
    K_star_exact = (1 + beta_star + Fraction(17, 10)) / 2
    assert K_star_exact == Fraction(3, 2)
    print("THEOREM_5A_EXACT_CROSSING: beta=3/10 (alpha=7*pi/20, 2*alpha=126 deg), 1+6b+b^2=289/100=(17/10)^2, K_cb=3/2 PASS")

    k4_lo, k4_hi = K_cb_bounds(Fraction(1, 2))
    assert Fraction(1780776406404, 10**12) < k4_lo < k4_hi < Fraction(1780776406405, 10**12)
    k3_lo, k3_hi = K_cb_bounds(Fraction(1, 3))
    assert Fraction(1548583770354, 10**12) < k3_lo < k3_hi < Fraction(1548583770355, 10**12)
    print(f"K_cb(pi/4) in [{frac_to_dec(k4_lo, 12)}, {frac_to_dec(k4_hi, 12)}] (exact (3+sqrt(17))/4)")
    print(f"K_cb(pi/3) in [{frac_to_dec(k3_lo, 12)}, {frac_to_dec(k3_hi, 12)}] (exact (2+sqrt(7))/3)")

    # 2. Certify C(S_{pi/6}, 2) > 3/2 via explicit witness t = 27/100, and C(S_{pi/4}, 2) = sqrt(2) < 3/2
    a6_lo, a6_hi = pi_lo / 6, pi_hi / 6
    p6_lo, p6_hi = psi_real_bounds(Fraction(27, 100), a6_lo, a6_hi, pi_lo, pi_hi)
    assert p6_lo > Fraction(15040411704, 10**10) > Fraction(3, 2)
    assert p6_hi < Fraction(15040411706, 10**10)
    print(f"C(S_{{pi/6}}, 2) >= psi_real(27/100, pi/6) in [{frac_to_dec(p6_lo, 10)}, {frac_to_dec(p6_hi, 10)}] > 3/2 PASS")

    sq2_lo, sq2_hi = rat_sqrt_bounds(Fraction(2, 1))
    assert Fraction(1414213562373, 10**12) < sq2_lo < sq2_hi < Fraction(1414213562374, 10**12)
    assert sq2_hi < Fraction(3, 2)
    print(f"C(S_{{pi/4}}, 2) = sqrt(2) in [{frac_to_dec(sq2_lo, 12)}, {frac_to_dec(sq2_hi, 12)}] < 3/2 PASS")

    # 3. Rigorous rational enclosure of alpha_* where sup_{t>=0} psi_real(t, alpha_*) = 3/2!
    #    Certified interval: alpha_* in [53717/10^5, 53718/10^5] = [0.53717, 0.53718] rad!
    alpha_L = Fraction(53717, 10**5)
    pl_lo, pl_hi = psi_real_bounds(Fraction(264, 1000), alpha_L, alpha_L, pi_lo, pi_hi)
    assert pl_lo > Fraction(3, 2), f"Expected > 3/2, got {frac_to_dec(pl_lo, 12)}"
    print(f"ALPHA_STAR_LOWER: at alpha_L=0.53717, psi_real(0.264) >= {frac_to_dec(pl_lo, 12)} > 3/2 PASS")

    alpha_U = Fraction(53718, 10**5)
    sU_lo, sU_hi, _, _ = sin_cos_bounds(alpha_U)
    disk_U_hi = round_up(pi_hi * sU_hi / (2 * alpha_U), 90)
    assert disk_U_hi < Fraction(3, 2)

    # Tail t >= 2: g(t) <= 2*sin(alpha_U)/sinh(2), lam(t) < 1
    sh1_lo, _ = sinh_bounds(Fraction(2, 1), bits=90)
    g_tail_hi = round_up(2 * sU_hi / sh1_lo, 90)
    rad_tail_hi = rat_sqrt_bounds(g_tail_hi * g_tail_hi + 4, iters=8, bits=90)[1]
    psi_tail_hi = (g_tail_hi + rad_tail_hi) / 2
    assert psi_tail_hi < Fraction(3, 2)

    # Small t in (0, 1/100]: g(t) <= disk_U_hi, lam(t) <= tanh(pi/(400*alpha_U))
    t_min = Fraction(1, 100)
    _, lam_min_hi = tanh_bounds(round_up(pi_hi * t_min / (4 * alpha_U), 90), bits=90)
    rad_small_hi = rat_sqrt_bounds(disk_U_hi * disk_U_hi + 4 * lam_min_hi * lam_min_hi, iters=8, bits=90)[1]
    psi_small_hi = (disk_U_hi + rad_small_hi) / 2
    assert psi_small_hi < Fraction(3, 2)

    # Adaptive branch-and-bound on [1/100, 2]
    stack = [(Fraction(1, 100), Fraction(2, 1))]
    intervals_checked = 0
    max_ub = Fraction(0)
    while stack:
        tl, th = stack.pop()
        _, ub = psi_real_interval_t(tl, th, alpha_U, sU_lo, sU_hi, pi_lo, pi_hi)
        if ub < Fraction(3, 2):
            intervals_checked += 1
            if ub > max_ub:
                max_ub = ub
        else:
            assert (th - tl) > Fraction(1, 10**8), f"Failed on [{tl}, {th}]"
            tm = (tl + th) / 2
            stack.append((tl, tm))
            stack.append((tm, th))
    assert max_ub < Fraction(3, 2)
    deg_L = alpha_L * 180 / pi_hi
    deg_U = alpha_U * 180 / pi_lo
    print(f"BISECTOR_UPPER: at alpha_U=0.53718, sup_{{t>=0}} psi_real <= {frac_to_dec(max_ub, 10)} < 3/2 ({intervals_checked} intervals) PASS")
    print(f"ALPHA_STAR_DEG in [{frac_to_dec(deg_L, 5)}, {frac_to_dec(deg_U, 5)}], 2*ALPHA_STAR_DEG in [{frac_to_dec(2*deg_L, 5)}, {frac_to_dec(2*deg_U, 5)}]")

    # 4. Exact Mobius pull-back strict interiority for L_{pi/4} (Theorem 4(b))
    assert 8 * 64 == 512 < 529 == 23 * 23
    assert 87 * 87 == 7569 < 8192 == 2 * 64 * 64
    inrad_lo = sq2_lo - 1
    wrad_hi = round_up(Fraction(1, 2) / sq2_lo, 100)
    assert wrad_hi < inrad_lo
    print(f"LENS_PI4_STRICT_INTERIOR: W(B_0) radius <= {frac_to_dec(wrad_hi, 10)} < 23/64 < inradius >= {frac_to_dec(inrad_lo, 10)} (512 < 529, 7569 < 8192) PASS")

    # 5. Universal Hadamard convex tail dominance at alpha = pi/4 (Theorem 6)
    tail_lo = round_down(Fraction(16, 5) / pi_hi, 100)
    tail_hi = round_up(Fraction(16, 5) / pi_lo, 100)
    assert Fraction(1018591635788, 10**12) < tail_lo < tail_hi < Fraction(1018591635789, 10**12)
    assert tail_lo > 1
    print(f"HADAMARD_TAIL_PI4: 16/(5*pi) in [{frac_to_dec(tail_lo, 12)}, {frac_to_dec(tail_hi, 12)}] > 1 PASS")

    # 6. Hadamard power-law dominance at alpha = pi/4, gamma = 1/2: exact sqrt(1 + sqrt(2))
    r_lo, _ = rat_sqrt_bounds(1 + sq2_lo)
    _, r_hi = rat_sqrt_bounds(1 + sq2_hi)
    assert Fraction(1553773974030, 10**12) < r_lo < r_hi < Fraction(1553773974031, 10**12)
    print(f"HADAMARD_GAMMA_HALF_PI4: sqrt(1+sqrt(2)) in [{frac_to_dec(r_lo, 12)}, {frac_to_dec(r_hi, 12)}] > 1 PASS")

    print("\nZERO_FLOAT_ALL_PASS")


if __name__ == "__main__":
    main()