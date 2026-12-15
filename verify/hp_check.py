"""50-digit mpmath high-precision verification for:
'Attainment of Crouzeix's Scalar and Completely Bounded Constants
on Cornered and Unbounded Convex Domains' by Lluis Eriksson.
"""
import mpmath as mp

mp.mp.dps = 60


def psi_real(t, alpha):
    if t == 0:
        return mp.pi * mp.sin(alpha) / (2 * alpha)
    lam = mp.tanh(mp.pi * t / (4 * alpha))
    g = 2 * mp.sin(alpha) * lam / mp.sinh(t)
    if g <= 1 - lam * lam:
        return mp.mpf(1)
    return (g + mp.sqrt(g * g + 4 * lam * lam)) / 2


def psi_imag(phi, alpha):
    if phi == 0:
        return mp.pi * mp.sin(alpha) / (2 * alpha)
    lam = mp.tan(mp.pi * phi / (4 * alpha))
    b = 2 * mp.sqrt(mp.sin(alpha) ** 2 - mp.sin(phi) ** 2)
    g = b * lam / mp.sin(phi)
    if g <= 1 - lam * lam:
        return mp.mpf(1)
    return (g + mp.sqrt(g * g + 4 * lam * lam)) / 2


def K_cb(alpha):
    beta = 1 - 2 * alpha / mp.pi
    return (1 + beta + mp.sqrt(1 + 6 * beta + beta * beta)) / 2


def max_psi_real(alpha):
    a0, b0 = mp.mpf(0), mp.mpf(2)
    gr = (mp.sqrt(5) - 1) / 2
    for _ in range(240):
        c0 = b0 - gr * (b0 - a0)
        d0 = a0 + gr * (b0 - a0)
        if psi_real(c0, alpha) > psi_real(d0, alpha):
            b0 = d0
        else:
            a0 = c0
    t_star = (a0 + b0) / 2
    return psi_real(t_star, alpha), t_star


def main():
    # 1. Exact crossing of K_cb at alpha = 7*pi/20
    k_cross = K_cb(7 * mp.pi / 20)
    assert abs(k_cross - mp.mpf("1.5")) < mp.mpf("1e-55")
    k_pi4 = K_cb(mp.pi / 4)
    assert abs(k_pi4 - (3 + mp.sqrt(17)) / 4) < mp.mpf("1e-55")
    k_pi3 = K_cb(mp.pi / 3)
    assert abs(k_pi3 - (2 + mp.sqrt(7)) / 3) < mp.mpf("1e-55")
    print(f"K_cb(7*pi/20) = {mp.nstr(k_cross, 30)}")
    print(f"K_cb(pi/4)    = {mp.nstr(k_pi4, 30)}")
    print(f"K_cb(pi/3)    = {mp.nstr(k_pi3, 30)}")

    # 2. Exact C(S_{pi/6}, 2) and C(S_{pi/4}, 2)
    c6, t6 = max_psi_real(mp.pi / 6)
    assert c6 > mp.mpf("1.5040431405") and c6 < mp.mpf("1.5040431406")
    p6_witness = psi_real(mp.mpf("0.27"), mp.pi / 6)
    assert p6_witness > mp.mpf("1.5040411704") and p6_witness < mp.mpf("1.5040411706")
    c4, t4 = max_psi_real(mp.pi / 4)
    assert abs(c4 - mp.sqrt(2)) < mp.mpf("1e-50")
    print(f"C(S_{{pi/6}}, 2) = {mp.nstr(c6, 30)} at t = {mp.nstr(t6, 20)}")
    print(f"psi_real(0.27, pi/6) = {mp.nstr(p6_witness, 30)}")
    print(f"C(S_{{pi/4}}, 2) = {mp.nstr(c4, 30)}")

    # 3. Exact 2x2 crossing alpha_* where max_{t>=0} psi_real(t, alpha_*) = 3/2
    lo, hi = mp.pi / 6, mp.pi / 4
    for _ in range(180):
        mid = (lo + hi) / 2
        val, _ = max_psi_real(mid)
        if val > mp.mpf("1.5"):
            lo = mid
        else:
            hi = mid
    alpha_star = (lo + hi) / 2
    assert mp.mpf("0.537176446") < alpha_star < mp.mpf("0.537176447")
    deg_star = alpha_star * 180 / mp.pi
    assert mp.mpf("30.777943") < deg_star < mp.mpf("30.777944")
    print(f"alpha_* (rad)   = {mp.nstr(alpha_star, 35)}")
    print(f"alpha_* (deg)   = {mp.nstr(deg_star, 30)}")
    print(f"2*alpha_* (deg) = {mp.nstr(2 * deg_star, 30)}")

    # 4. Exact phase transition at alpha = pi/4: (pi*sin(a)/(2a))^2 / 3 + (2/3)*sin^2(a) == 1
    a4 = mp.pi / 4
    pt = (mp.pi * mp.sin(a4) / (2 * a4)) ** 2 / 3 + mp.mpf(2) / 3 * mp.sin(a4) ** 2
    assert abs(pt - 1) < mp.mpf("1e-55")
    # Check psi_imag beats disk for alpha > pi/4 (e.g. alpha = pi/3)
    p_imag_60 = psi_imag(mp.pi / 6, mp.pi / 3)
    disk_60 = mp.pi * mp.sin(mp.pi / 3) / (2 * mp.pi / 3)
    assert p_imag_60 > disk_60
    print(f"alpha=pi/3: disk={mp.nstr(disk_60, 20)}, psi_imag(pi/6)={mp.nstr(p_imag_60, 20)}")

    # 5. Exact Hadamard integral verification for alpha in {pi/6, pi/4, pi/3} and gamma in {1/4, 1/2, 1}
    for a_val, a_name in [(mp.pi / 6, "pi/6"), (mp.pi / 4, "pi/4"), (mp.pi / 3, "pi/3")]:
        s = mp.pi / (2 * a_val)
        for g_val in [mp.mpf("0.25"), mp.mpf("0.5"), mp.mpf("1.0")]:
            # Direct quadrature of (1/pi) * int_0^inf 4 s^2 t^{2s - 2} / (t^{2s} + 1)^2 * t^{1 + gamma} dt
            integrand = lambda t: (4 * s * s * mp.power(t, 2 * s - 1 + g_val)) / ((mp.power(t, 2 * s) + 1) ** 2)
            num_val = mp.quad(integrand, [0, 1, mp.inf]) / mp.pi
            exact_val = g_val / mp.sin(a_val * g_val)
            assert abs(num_val - exact_val) < mp.mpf("1e-35"), f"Mismatch at {a_name}, g={g_val}"
            loss_val = mp.power(mp.cos(a_val), 1 + g_val) / mp.sin(a_val)
            ratio = exact_val / loss_val
            assert ratio > mp.tan(a_val) / a_val > 1
    # Check tail bound at alpha = pi/4: 16/(5*pi)
    tail_pi4 = mp.mpf(16) / (5 * mp.pi)
    tail_int = mp.quad(lambda t: 16 * t**3 / ((t**4 + 1) ** 2), [1 / mp.sqrt(2), 1, mp.inf]) / (mp.pi * (1 / mp.sqrt(2))) * (1 / mp.sqrt(2))
    # Note: loss = delta n(t0) / d0 = delta n(t0) * sqrt(2); gain_tail = (1/pi) * int_{t0}^inf 16 t^2/(t^4+1)^2 * (t/t0) * delta n(t0) dt
    # So gain_tail / loss = (1/pi) * (1/t0) * (1/sqrt(2)) * int_{t0}^inf 16 t^3 / (t^4+1)^2 dt = (1/pi) * int = 16/(5*pi)!
    assert abs(tail_int - tail_pi4) < mp.mpf("1e-45")
    assert mp.mpf("1.018591635788") < tail_pi4 < mp.mpf("1.018591635789")
    print(f"Hadamard tail 16/(5*pi) = {mp.nstr(tail_pi4, 30)}")

    # 6. Check gamma = 1/2 at alpha = pi/4: exact ratio = sqrt(1 + sqrt(2))
    r_half_45 = (mp.mpf("0.5") * mp.sin(mp.pi / 4)) / (mp.sin(mp.pi / 8) * mp.power(mp.cos(mp.pi / 4), mp.mpf("1.5")))
    assert abs(r_half_45 - mp.sqrt(1 + mp.sqrt(2))) < mp.mpf("1e-55")
    print(f"Hadamard ratio (alpha=pi/4, gamma=1/2) = {mp.nstr(r_half_45, 30)}")

    # 7. Exact Mobius pull-back strict interiority for L_{pi/4}
    inrad = mp.sqrt(2) - 1
    wrad = 1 / (2 * mp.sqrt(2))
    assert wrad < inrad
    print(f"L_{{pi/4}} W(B_0) radius = {mp.nstr(wrad, 20)} < inradius = {mp.nstr(inrad, 20)}")

    print("\nHP_ALL_PASS")


if __name__ == "__main__":
    main()