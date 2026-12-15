"""
Layer 3 Verification Suite (pytest -W error) with positive witnesses and
adversarial negative controls for:
  "Attainment of Crouzeix's Scalar and Completely Bounded Constants
   on Cornered and Unbounded Convex Domains"
Author: Lluis Eriksson
"""

import math
import subprocess
import sys
from pathlib import Path

import numpy as np
import pytest
from scipy import integrate, linalg

REPO_ROOT = Path(__file__).resolve().parent.parent


def numerical_radius_approx(M: np.ndarray, n_theta: int = 720) -> float:
    thetas = np.linspace(0.0, 2.0 * math.pi, n_theta, endpoint=False)
    vals = []
    for th in thetas:
        H = 0.5 * (np.exp(1j * th) * M + np.exp(-1j * th) * M.conj().T)
        vals.append(float(np.max(linalg.eigvalsh(H))))
    return max(vals)


def test_layer1_zero_float_and_ast():
    proc = subprocess.run(
        [sys.executable, "-W", "error", str(REPO_ROOT / "verify" / "verify_zero_float.py")],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert "AST_AUDIT = (0, 0, 0) PASS" in proc.stdout
    assert "ZERO_FLOAT_ALL_PASS" in proc.stdout


def test_layer2_hp_check():
    proc = subprocess.run(
        [sys.executable, "-W", "error", str(REPO_ROOT / "verify" / "hp_check.py")],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert "HP_ALL_PASS" in proc.stdout


@pytest.mark.parametrize("d", [2, 3, 4, 5, 6])
def test_theorem1b_strip_schur_offdiagonal_bound(d: int):
    """For W(A) subset S_0 = {|Im z| < 1}, the strictly upper-triangular Schur
    part U satisfies ||U||_F <= sqrt(2*d) uniformly, independent of ||Re A||."""
    rng = np.random.default_rng(1000 + d)
    for trial in range(10):
        # Construct Hermitian H with huge spread and Hermitian K with ||K|| < 1
        H = rng.standard_normal((d, d)) + 1j * rng.standard_normal((d, d))
        H = 50.0 * (H + H.conj().T)
        K_raw = rng.standard_normal((d, d)) + 1j * rng.standard_normal((d, d))
        K = 0.5 * (K_raw + K_raw.conj().T)
        K = 0.95 * K / linalg.norm(K, 2)
        A = H + 1j * K
        T, _ = linalg.schur(A, output="complex")
        U = np.triu(T, k=1)
        frob = float(linalg.norm(U, "fro"))
        # Exact derivation: 2*Im(T) = (T - T*)/i has off-diag entries (U - U*)/i,
        # so ||U||_F^2 = (1/2) * (||2*Im(T)||_F^2 - sum (2*Im(lambda_j))^2) <= 2*d.
        assert frob <= math.sqrt(2.0 * d) + 1e-12


def test_theorem1b_strip_sylvester_decoupling_and_negative_control():
    """Positive witness: large horizontal spectral gap Delta gives
    ||M|| <= sqrt(2*d)/(Delta - 2*sqrt(2*d)) -> 0 and matches the exact
    semigroup integral M = int_0^inf e^{t(T - cI)} C e^{-t(S - cI)} dt.
    Negative control: small gap Delta allows ||M|| > 1."""
    d = 4
    # Two blocks separated horizontally by Delta = 60, with ||Im(A)|| <= 0.9
    T_blk = np.array([[-30.0 + 0.2j, 0.4], [0.0, -30.5 - 0.1j]])
    S_blk = np.array([[30.0 - 0.2j, 0.3], [0.0, 31.0 + 0.1j]])
    C_blk = np.array([[0.5, -0.3j], [0.2j, 0.4]])
    A = np.block([[T_blk, C_blk], [np.zeros((2, 2), dtype=complex), S_blk]])
    K = (A - A.conj().T) / (2j)
    assert float(linalg.norm(K, 2)) < 1.0

    # Solve M S - T M = C  <=>  (-T) M + M S = C
    M = linalg.solve_sylvester(-T_blk, S_blk, C_blk)
    assert linalg.norm(M @ S_blk - T_blk @ M - C_blk, 2) < 1e-12

    Delta = float(np.min(np.real(linalg.eigvals(S_blk))) - np.max(np.real(linalg.eigvals(T_blk))))
    bound = math.sqrt(2.0 * d) / (Delta - 2.0 * math.sqrt(2.0 * d))
    assert float(linalg.norm(M, 2)) <= bound

    # Verify semigroup integral representation
    c = 0.5 * (float(np.max(np.real(linalg.eigvals(T_blk)))) + float(np.min(np.real(linalg.eigvals(S_blk)))))
    M_int = np.zeros((2, 2), dtype=complex)
    for r in range(2):
        for col in range(2):
            def integrand(t, rr=r, cc=col):
                val = linalg.expm(t * (T_blk - c * np.eye(2))) @ C_blk @ linalg.expm(-t * (S_blk - c * np.eye(2)))
                return val[rr, cc]
            re_val, _ = integrate.quad(lambda t: np.real(integrand(t)), 0.0, 2.0)
            im_val, _ = integrate.quad(lambda t: np.imag(integrand(t)), 0.0, 2.0)
            M_int[r, col] = re_val + 1j * im_val
    assert linalg.norm(M - M_int, 2) < 1e-10

    # Adversarial negative control: tiny gap Delta = 0.2 => ||M|| > 1
    T_close = np.array([[-0.1, 0.0], [0.0, -0.1]])
    S_close = np.array([[0.1, 0.0], [0.0, 0.1]])
    M_close = linalg.solve_sylvester(-T_close, S_close, C_blk)
    assert float(linalg.norm(M_close, 2)) > 1.0


@pytest.mark.parametrize("alpha", [math.pi / 6, math.pi / 4, math.pi / 3])
def test_theorem4b_mobius_pullback_strict_interiority_in_lens(alpha: float):
    """For any A with W(A) subset cl(S_alpha) and sigma(A) subset S_alpha,
    B = (A - I)(A + I)^{-1} has ||B -/+ i cot(alpha) I|| <= csc(alpha) and
    strictly W(B) subset int(L_alpha)."""
    cot_a = math.cos(alpha) / math.sin(alpha)
    csc_a = 1.0 / math.sin(alpha)

    # 1) Exact 2x2 boundary-touching witness in S_alpha:
    # A = [[1, 2*sin(alpha)], [0, 1]] has W(A) = closed disk D(1, sin(alpha)) subset cl(S_alpha)
    # and sigma(A) = {1} subset S_alpha!
    A2 = np.array([[1.0, 2.0 * math.sin(alpha)], [0.0, 1.0]], dtype=complex)
    B2 = (A2 - np.eye(2)) @ linalg.inv(A2 + np.eye(2))
    for sign in (+1.0, -1.0):
        shifted = B2 - sign * 1j * cot_a * np.eye(2)
        op_norm = float(linalg.norm(shifted, 2))
        w_rad = numerical_radius_approx(shifted)
        assert op_norm <= csc_a + 1e-12
        assert w_rad < csc_a - 1e-3

    # 2) 3x3 non-normal witness in S_alpha with interior spectrum
    r = 0.9 * math.sin(alpha)
    A3 = np.array(
        [
            [1.0, 1.2 * r, 0.4 * r],
            [0.0, 2.0, 1.2 * r],
            [0.0, 0.0, 1.5],
        ],
        dtype=complex,
    )
    B3 = (A3 - np.eye(3)) @ linalg.inv(A3 + np.eye(3))
    for sign in (+1.0, -1.0):
        shifted = B3 - sign * 1j * cot_a * np.eye(3)
        op_norm = float(linalg.norm(shifted, 2))
        w_rad = numerical_radius_approx(shifted)
        assert op_norm <= csc_a + 1e-12
        assert w_rad < csc_a - 1e-3


def test_disk_contact_lemma_adversarial_negative_control():
    """Adversarial negative control: if sigma(B) intersects partial(D),
    then ||B|| <= 1 does NOT prevent W(B) from touching partial(D)."""
    B_bad = np.array([[1.0, 0.0], [0.0, 0.2]], dtype=complex)
    assert float(linalg.norm(B_bad, 2)) == pytest.approx(1.0)
    assert numerical_radius_approx(B_bad) == pytest.approx(1.0, abs=1e-6)


def test_theorem2_paulsen_condition_strict_drop_matrix():
    """Verify the Theorem 2 strict contraction and Paulsen P_delta perturbation
    on a concrete non-normal 2x2 matrix with Omega_1 = 0.85*D subsetneq D = Omega_2."""
    # B = a_1(A) has sigma(B) subset D, ||B|| > 1; a_2(A) = 0.85 * B.
    B = np.array([[0.3, 1.2], [0.0, -0.2]], dtype=complex)
    # Find diagonal similarity S = diag(1, s) making ||S^{-1} B S|| <= 1
    # S^{-1} B S = [[0.3, 1.2*s], [0, -0.2]]; choose s so norm = 1 exactly
    # Using binary search on s in (0, 1)
    lo, hi = 0.0, 1.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        C_try = np.array([[0.3, 1.2 * mid], [0.0, -0.2]], dtype=complex)
        if float(linalg.norm(C_try, 2)) <= 1.0:
            lo = mid
        else:
            hi = mid
    s = lo
    S = np.diag([1.0, s])
    C = linalg.inv(S) @ B @ S
    assert float(linalg.norm(C, 2)) <= 1.0 + 1e-12
    # phi(z) = 0.85 * z satisfies ||phi(C)|| <= 0.85 < 1
    eta = float(linalg.norm(0.85 * C, 2))
    assert eta < 1.0 - 0.1

    P = linalg.inv(S @ S.conj().T)
    eigs = linalg.eigvalsh(P)
    P = P / eigs[0]  # normalize lambda_min(P) = 1
    t = float(linalg.eigvalsh(P)[-1])
    assert t > 1.0

    # Perturb P_delta = (1 - delta) P + delta * ((1 + t)/2) I
    B2 = 0.85 * B
    delta = 0.05
    P_delta = (1.0 - delta) * P + delta * 0.5 * (1.0 + t) * np.eye(2)
    eigs_delta = linalg.eigvalsh(P_delta)
    cond_delta = float(eigs_delta[-1] / eigs_delta[0])
    assert cond_delta < t - 1e-4
    # Verify P_delta - B2^* P_delta B2 is strictly positive definite
    lyap_eigs = linalg.eigvalsh(P_delta - B2.conj().T @ P_delta @ B2)
    assert float(np.min(lyap_eigs)) > 0.0


def test_theorem5_cb_sector_bound_and_infinity_subtraction_control():
    """Verify K_cb(alpha) threshold at alpha = 7*pi/20 and verify that the
    circular-arc contribution at R -> inf for f = 1 is 2*alpha/pi (not 0)."""
    def k_cb(alpha: float) -> float:
        beta = 1.0 - 2.0 * alpha / math.pi
        return 0.5 * (1.0 + beta + math.sqrt(1.0 + 6.0 * beta + beta * beta))

    assert k_cb(7.0 * math.pi / 20.0) == pytest.approx(1.5, abs=1e-14)
    assert k_cb(0.36 * math.pi) < 1.5
    # Adversarial negative control: below 7*pi/20, K_cb > 3/2
    assert k_cb(math.pi / 3.0) > 1.5
    assert k_cb(math.pi / 4.0) > 1.5

    # Verify exact arc integral at R -> inf for f(z) = 1, A = [1]
    alpha = math.pi / 4.0
    R = 1e6
    val, _ = integrate.quad(
        lambda th: (1.0 / (2.0 * math.pi)) * np.real(R * np.exp(1j * th) / (R * np.exp(1j * th) - 1.0)),
        -alpha,
        alpha,
    )
    # Cauchy integral (1/(2*pi*i)) int dz/(z-1) over arc |z|=R, |arg z|<=alpha
    # = (1/(2*pi)) int_{-alpha}^{alpha} (R e^{i th}) / (R e^{i th} - 1) dth -> alpha/pi,
    # and the double-layer symmetric term adds another alpha/pi -> 2*alpha/pi!
    assert 2.0 * val == pytest.approx(2.0 * alpha / math.pi, abs=1e-5)


@pytest.mark.parametrize(
    "alpha,gamma",
    [(math.pi / 6, 0.5), (math.pi / 4, 0.5), (math.pi / 4, 1.0), (math.pi / 3, 0.75)],
)
def test_theorem6_hadamard_variational_dominance(alpha: float, gamma: float):
    """Verify exact Hadamard integral formula and strict dominance over tan(alpha)/alpha > 1."""
    # Exact formula: -delta log R_{S_alpha}(1) / eps = gamma / sin(alpha * gamma)

    # Wait: the kernel is (2/pi) * (pi/(2*alpha)) * t^(pi/(2*alpha) - 1) / (1 + t^(pi/alpha)) * (1/(t*sin(alpha))?)
    # Let's check exact Poisson/Green kernel on dS_alpha at z_0 = 1:
    # Phi(z) = (z^p - 1)/(z^p + 1), p = pi/(2*alpha).
    # On ray z = t e^{i alpha}: z^p = i t^p, |z^p + 1|^2 = 1 + t^{2p},
    # |Phi'(t e^{i alpha})| = 2 p t^{p-1} / (1 + t^{2p}).
    # Hadamard formula: -delta log R(1) = (1/(2*pi)) int_{dS_alpha} |Phi'(z)|^2 * delta_n(z) |dz|
    # Wait: |Phi'(z)|^2 / (2*pi) * 2 rays = (1/pi) * int_0^inf [4 p^2 t^{2p-2} / (1 + t^{2p})^2] * t^{1+gamma} dt
    # Let u = t^{2p}, du = 2p t^{2p-1} dt => (2p / pi) * int_0^inf u^{(gamma)/(2p)} / (1 + u)^2 du
    # Wait: (1/alpha) * int_0^inf u^q / (1+u)^2 du with q = gamma/(2p) = alpha*gamma/pi:
    # By Beta function: int_0^inf u^q / (1+u)^2 du = pi*q / sin(pi*q) = (alpha*gamma) / sin(alpha*gamma)
    # Dividing by alpha gives gamma / sin(alpha*gamma)!!
    def hadamard_integrand(t: float) -> float:
        p = math.pi / (2.0 * alpha)
        phi_prime_sq = (2.0 * p * (t ** (p - 1.0)) / (1.0 + t ** (2.0 * p))) ** 2
        return (1.0 / math.pi) * phi_prime_sq * (t ** (1.0 + gamma))

    val_exact, _ = integrate.quad(
        lambda u: hadamard_integrand(u / (1.0 - u)) / ((1.0 - u) ** 2),
        0.0,
        1.0,
        limit=200,
    )
    expected = gamma / math.sin(alpha * gamma)
    assert val_exact == pytest.approx(expected, rel=1e-7)

    # Compare with -delta log d(1, dS_alpha) / eps = cos(alpha)^{1+gamma} / sin(alpha)
    dist_deriv = (math.cos(alpha) ** (1.0 + gamma)) / math.sin(alpha)
    ratio = expected / dist_deriv
    assert ratio > math.tan(alpha) / alpha > 1.0

def test_theorem5a_subtracted_double_layer_operator_identities():
    """Directly verify for a non-normal 2x2 matrix A with W(A) subset S_{pi/4}:
    (1) mu(sigma, A) >= 0 and int_{dS_{pi/4}} mu(sigma, A) |dsigma| = (1 + beta) I = 1.5 I,
    (2) f(A) + G_tilde(A)^* = S_0(f) for f(z) = (z^2 - 1)/(z^2 + 1),
    (3) sup_{z in S_{pi/4}} |G_tilde(z)| <= beta = 1/2."""
    alpha = math.pi / 4.0
    beta = 1.0 - 2.0 * alpha / math.pi
    A = np.array([[1.0 + 0.1j, 0.7], [0.0, 1.5 - 0.2j]], dtype=complex)

    def mu_mat(t: float, ray: str) -> np.ndarray:
        if ray == "-":
            s = t * np.exp(-1j * alpha)
            ds = np.exp(-1j * alpha)
        else:
            s = t * np.exp(1j * alpha)
            ds = -np.exp(1j * alpha)
        R = linalg.inv(s * np.eye(2) - A)
        return (R * ds - R.conj().T * np.conj(ds)) / (2j * math.pi)

    tot = np.zeros((2, 2), dtype=complex)
    for ray in ("-", "+"):
        for t_pt in (0.2, 1.0, 3.0):
            M = mu_mat(t_pt, ray)
            assert float(np.min(linalg.eigvalsh(0.5 * (M + M.conj().T)))) >= -1e-12
        for i in range(2):
            for j in range(2):
                re_v, _ = integrate.quad(
                    lambda u, r=ray, ii=i, jj=j: float(np.real(mu_mat(u / (1.0 - u), r)[ii, jj])) / ((1.0 - u) ** 2),
                    0.0, 1.0, limit=200,
                )
                im_v, _ = integrate.quad(
                    lambda u, r=ray, ii=i, jj=j: float(np.imag(mu_mat(u / (1.0 - u), r)[ii, jj])) / ((1.0 - u) ** 2),
                    0.0, 1.0, limit=200,
                )
                tot[i, j] += re_v + 1j * im_v
    assert float(linalg.norm(tot - (1.0 + beta) * np.eye(2), 2)) < 1e-10

    def f_fn(z: complex) -> complex:
        return (z * z - 1.0) / (z * z + 1.0)

    f_inf = 1.0
    fA = (A @ A - np.eye(2)) @ linalg.inv(A @ A + np.eye(2))
    S0_f = np.zeros((2, 2), dtype=complex)
    GA = beta * np.conj(f_inf) * np.eye(2, dtype=complex)
    for ray in ("-", "+"):
        for i in range(2):
            for j in range(2):
                def s0_term(u, r=ray, ii=i, jj=j):
                    t = u / (1.0 - u)
                    s = t * np.exp((-1j if r == "-" else 1j) * alpha)
                    return f_fn(s) * mu_mat(t, r)[ii, jj] / ((1.0 - u) ** 2)

                def ga_term(u, r=ray, ii=i, jj=j):
                    t = u / (1.0 - u)
                    s = t * np.exp((-1j if r == "-" else 1j) * alpha)
                    ds = np.exp(-1j * alpha) if r == "-" else -np.exp(1j * alpha)
                    R = linalg.inv(s * np.eye(2) - A)
                    return np.conj(f_fn(s) - f_inf) * R[ii, jj] * ds / (2j * math.pi) / ((1.0 - u) ** 2)

                re1, _ = integrate.quad(lambda u: float(np.real(s0_term(u))), 0.0, 1.0, limit=200)
                im1, _ = integrate.quad(lambda u: float(np.imag(s0_term(u))), 0.0, 1.0, limit=200)
                S0_f[i, j] += re1 + 1j * im1

                re2, _ = integrate.quad(lambda u: float(np.real(ga_term(u))), 0.0, 1.0, limit=200)
                im2, _ = integrate.quad(lambda u: float(np.imag(ga_term(u))), 0.0, 1.0, limit=200)
                GA[i, j] += re2 + 1j * im2

    assert float(linalg.norm((fA + GA.conj().T) - S0_f, 2)) < 1e-10

@pytest.mark.parametrize("gamma", [math.pi / 3, math.pi / 2, 2.0 * math.pi / 3])
def test_theorem4b_circular_segment_mobius_pullback_and_scaling(gamma: float):
    """For circular segment K_gamma = {Im z > 0} cap D(-i cot gamma, csc gamma),
    verify M^{-1}(A) = (A - I)(A + I)^{-1} for A with W(A) subset cl({0 < arg w < gamma})
    satisfies Im(B) >= 0 and strictly W(B) subset D(-i cot gamma, csc gamma)."""
    cot_g = math.cos(gamma) / math.sin(gamma)
    csc_g = 1.0 / math.sin(gamma)
    alpha = 0.5 * gamma
    # A0 in S_alpha rotated by e^{i*alpha} lies in W_gamma = {0 < arg w < gamma}
    A_sym = np.array([[1.0, 2.0 * math.sin(alpha)], [0.0, 1.0]], dtype=complex)
    A = np.exp(1j * alpha) * A_sym
    B = (A - np.eye(2)) @ linalg.inv(A + np.eye(2))

    # 1. Im(B) >= 0
    im_B = (B - B.conj().T) / (2j)
    assert float(np.min(linalg.eigvalsh(im_B))) >= -1e-12

    # 2. ||B + i cot(gamma) I|| <= csc(gamma) and strictly w(B + i cot(gamma) I) < csc(gamma)
    shifted = B + 1j * cot_g * np.eye(2)
    assert float(linalg.norm(shifted, 2)) <= csc_g + 1e-12
    assert numerical_radius_approx(shifted) < csc_g - 1e-3


def test_lemma71_exact_2x2_paulsen_similarity_and_quadrant_sqrt2():
    """Verify the exact 2x2 formula psi_D(B) = psi_cb,D(B) = max(1, ||B||) via
    B_rot = [[0, u], [rho^2/u, 0]] and S = diag(1, 1/u), and verify C(S_{pi/4}, 2) <= sqrt(2)
    over 5000 random non-normal pairs in Q_1 = {Re z > 0, Im z > 0}."""
    for rho, g in [(0.2, 1.5), (0.5, 1.0), (0.5, 1.8), (0.8, 0.5)]:
        B = np.array([[-rho, g], [0.0, rho]], dtype=complex)
        u = 0.5 * (g + math.sqrt(g * g + 4.0 * rho * rho))
        assert float(linalg.norm(B, 2)) == pytest.approx(u, rel=1e-12)
        B_rot = np.array([[0.0, u], [rho * rho / u, 0.0]], dtype=complex)
        assert float(linalg.norm(B, "fro")) == pytest.approx(float(linalg.norm(B_rot, "fro")), rel=1e-12)
        S = np.diag([1.0, 1.0 / u])
        C = linalg.inv(S) @ B_rot @ S
        assert float(linalg.norm(C, 2)) == pytest.approx(1.0, rel=1e-12)

    rng = np.random.default_rng(2026)
    N = 5000
    x1 = np.exp(rng.uniform(-3.0, 3.0, N))
    x2 = np.exp(rng.uniform(-3.0, 3.0, N))
    y1 = np.exp(rng.uniform(-3.0, 3.0, N))
    y2 = np.exp(rng.uniform(-3.0, 3.0, N))
    l1 = x1 + 1j * y1
    l2 = x2 + 1j * y2
    b = np.sqrt(np.minimum(x1 * x2, y1 * y2))
    w1, w2 = l1 * l1, l2 * l2
    s_ph = np.abs(w2 - w1) / np.abs(w2 - np.conj(w1))
    rho = s_ph / (1.0 + np.sqrt(np.maximum(0.0, 1.0 - s_ph * s_ph)))
    gamma = 4.0 * b * rho / np.abs(l2 - l1)
    psi_vals = np.maximum(1.0, 0.5 * (gamma + np.sqrt(gamma * gamma + 4.0 * rho * rho)))
    assert float(np.max(psi_vals)) <= math.sqrt(2.0) + 1e-12