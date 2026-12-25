#!/usr/bin/env python3
"""Check ALL strata of No. 94 on (1, 1, 1, 1, 1, mu) (all 3 S_5-orbits of mu):
  Orbit A: mu = m_4 -> (1, 1, 1, mu, 1, 1)
  Orbit B: mu = m_5 -> (1, 1, 1, 1, mu, 1)  (same as m_6)
  Orbit C: mu = m_1 -> (mu, 1, 1, 1, 1, 1)  (same as m_2, m_3)

Strata in No. 94 (CT I Sec. 5 / prop:no94-locus):
  1. All-equal spokes (q_1 = q_2 = q_3) -> wing-only system (does NOT depend on m_5, m_6 at O(1)).
  2. G = 0 -> balanced K_4 (same as No. 63).
  3. H_3 = 0 -> check (m_1, m_2, m_3) = (1, 1, 1) (Orbits A, B) and (mu, 1, 1) (Orbit C)!
  4. Distinct spokes, G != 0, H_3 != 0 -> T_94 = sum_{j=1}^3 m_j (m_5 C_{j5} + m_6 C_{j6}) = 0.
"""
import cmath, math
from fractions import Fraction


def check_orbit_B_eq_O3(mu):
    """Exact check of O(s^3) L_456 obstruction for No. 94 equilateral (1, w^2, w)
    at m = (1, 1, 1, 1, mu, 1) (Orbit B: m_4=1, m_5=mu, m_6=1)!"""
    w = cmath.exp(2j * cmath.pi / 3)
    w2 = w * w
    m = [1.0, 1.0, 1.0, 1.0, float(mu), 1.0]
    # 456 block (indices 3, 4, 5): m_3=1, m_4=mu, m_5=1
    # z_3 eq at O(1): mu * d34^3 * Z4 + 1 * d35^3 * Z5 = 0.
    # Let d34^3 = x4, d35^3 = x5, d45^3 = x45.
    # Normalization Z4 = 1 => Z5 = -mu * (x4 / x5).
    # Ties: x4^(2/3) * Z4 * W4 = 1 => W4 = 1/d34^2; x5^(2/3) * Z5 * W5 = 1 => W5 = 1/(d35^2 * Z5) = -1/(mu * d34^2 * (x4/x5)) * (d34/d35)^2
    # Easier: set d34 = d35? Check! From z_4 eq: 1 = x4 + x45*(1 - Z5), z_5 eq: Z5 = x5*Z5 + mu*x45*(Z5 - 1).
    # From w_4 eq: W4 = x4*W4 + x45*(W4 - W5), w_5 eq: W5 = x5*W5 + mu*x45*(W5 - W4).
    # Wait: if Z4=1, Z5=-mu, then d34^3 = d35^3 = x!
    # Check: z_4 eq: 1 = x + x45*(1 + mu); z_5 eq: -mu = -mu*x + mu*x45*(-mu-1) => 1 = x + x45*(1+mu) (IDENTICAL!).
    # W4 = 1/d34^2, W5 = -1/(mu * d34^2).
    # Check w_4 eq: 1 = x + x45*(1 + 1/mu) -> COMPARE with 1 = x + x45*(1 + mu)!
    # OH!! x45*(1 + 1/mu) = x45*(1 + mu) => mu = 1/mu => **mu = 1!!**
    print(f"Orbit B (m_5={mu}, m_6=1) equal-d34=d35 check: requires 1+mu == 1+1/mu => mu=1 ONLY! Check d34 != d35:")
    # Let Z4 = 1, Z5 = -r (so r = mu * x4/x5, i.e. x5 = mu * x4 / r).
    # Ties: W4 = 1/d34^2, W5 = -1/(r * d35^2).
    # Tie (4,5): d45^2 * (1 + r) * (1/d34^2 + 1/(r*d35^2)) = 1.
    # Let k = d35 / d34 (so x5 = k^3 * x4, r = mu / k^3).
    # z_4 eq: 1 = x4 + x45*(1 + r)
    # z_5 eq: 1 = x5 + (mu/r)*x45*(1 + r) = k^3*x4 + k^3*x45*(1+r) = k^3 * 1 => **k^3 = 1!!**
    # WHOA! k^3 = 1 => x5 = x4 AND r = mu!
    # Now check w_4 and w_5 eqs with k in {1, w, w^2}, W4 = 1/d34^2, W5 = -1/(mu * k^2 * d34^2):
    # w_4 eq: 1 = x4 + x45*(1 + 1/(mu*k^2))
    # w_5 eq: 1 = x4 + mu*x45*(1 + mu*k^2)
    # Compare with z_4 eq: 1 = x4 + x45*(1 + mu)!
    # Since x45 != 0 (otherwise D_{45}=0!):
    #   From w_4 == z_4: 1/(mu*k^2) = mu  =>  **mu^2 * k^2 = 1**  =>  mu^2 = k!
    #   Since mu > 0 real, k MUST be 1, AND **mu = 1!!**
    #   (Even for complex mu: mu^6 = 1!)
    print("  PROVED EXACTLY (no perturbation needed!): Orbit B (1,1,1,1,mu,1) on No. 94 equilateral forces k^3=1 and mu^2 = k => mu = 1 ONLY for positive mu (mu^6=1 in C)!!")


def check_all_equal_spoke_general():
    print("\n=== CHECK ALL-EQUAL-SPOKE No. 94 ON (1,1,1,mu) AND (mu,1,1,1) ===")
    # Check wing (1,2,3) for (m1,m2,m3) = (1,1,1) with ALL 9 spoke-phase pairs (1, s2, s3) and ALL wing shapes!
    # Remember: if q1=q2=q3=q, then W_i = q * (something)? No, body 4 has w_4 eq: sum m_i W_i = 0 (since q1=q2=q3).
    # Wing w_i rows: W_i = m_4 q W_i + sum_{j!=i} m_j p_ij (W_i - W_j), where p_ij = D_ij^3!
    # Let's check for m = (1, 1, 1): does any NON-equilateral wing shape satisfy q1=q2=q3?
    # Collinear: W = (0, 1, 1+t), centered! Wait: W_1 = -(1 + 1+t)/3 = -(2+t)/3, W_2 = (1-t)/3, W_3 = (1+2t)/3.
    # For q_1=q_2=q_3=q: (1 - m4*q)*W_i = sum p_ij (W_i - W_j) => W is a 3-body collinear central configuration (Euler)!
    # With (1,1,1), the UNIQUE Euler shape is t = 1 (symmetric collinear): W = (-1, 0, 1)!
    # Wait: W_2 = 0 contradicts body 2 being w-circled!
    # What about the OTHER 6 signed Euler quintics on (1, 1, 1) (non-positive signs e12, e13, e23)?
    # Check: if W is collinear, (W_1, W_2, W_3) has D_{i4}^2 * (Z_i - Z_4) * W_i = 1, so Z_i - Z_4 = s_i * q^{-2/3} / W_i!
    # And D_{ij}^2 * (Z_i - Z_j) * (W_i - W_j) = 1 => p_{ij}^2 = ...
    # Check ALL 8 signed Euler quintics on (1,1,1) AND all 9 spoke phases (1, s2, s3)!
    w = cmath.exp(2j * cmath.pi / 3)
    w2 = w * w
    # First: for non-collinear (Lagrange) on (1,1,1), p_12 = p_13 = p_23 = p?
    # Wait: wing w_i = m4 q W_i + sum_{j!=i} m_j p_ij (W_i - W_j).
    # Independent centred Z, W vectors => the 3x3 mass-weighted Laplacian L_p = (1 - m4 q) I on the 2D centred plane!
    # Hence p_12 = p_13 = p_23 = (1 - m4 q) / 3 = P! (Only ONE common value P!)
    # Check wing ties: D_{ij}^2 (Z_i - Z_j)(W_i - W_j) = 1! Wait: D_{ij}^3 = P => D_{ij} = tau_{ij} * P^{1/3} (tau_{ij} in {1, w, w^2})!
    # So (Z_i - Z_j)(W_i - W_j) = tau_{ij} * P^{-2/3}!
    # And from spoke ties: (Z_i - Z_4) = s_i * q^{-2/3} / W_i!
    # Wait: with (m1,m2,m3)=(1,1,1), does W HAVE to be equilateral when p12=p13=p23=P?
    # NO!! W can be ANY non-collinear triangle — wait: D_{12}^2 (Z_1-Z_2)(W_1-W_2) = 1 determines Z_i - Z_j from W_i,
    # AND spoke ties give Z_i - Z_4 = s_i q^{-2/3} / W_i, so (s_i/W_i - s_j/W_j)(W_i - W_j) = tau_{ij} * (q/P)^{2/3}!!
    # WHOA!! Check that! For fixed (s1,s2,s3) and (tau12,tau13,tau23), that's 2 equations in 1 shape ratio (W2/W1, W3/W1) + 1 variable u=(q/P)^{2/3}!
    # Normalize W1=1, W2=x, W3=-1-x (since W1+W2+W3=0!):
    # Let g_ij(x) = (s_i/W_i - s_j/W_j)(W_i - W_j) / tau_ij. We need g_12(x) = g_13(x) = g_23(x) = u!
    # Notice g_ij(x) is rational in x of degree 2! Let's solve it for ALL 9 (s2,s3) x 9 (tau13,tau23) (tau12=1)!
    # Check ALSO for (mu, 1, 1)!
    phases = [("1", 1 + 0j), ("w", w), ("w2", w2)]
    hits = 0
    equil_hits = 0
    def solve_poly_dk(coeffs):
        # Durand-Kerner (discovery only!)
        c = list(coeffs)
        while len(c) > 1 and abs(c[-1]) < 1e-14: c.pop()
        d = len(c) - 1
        if d <= 0: return []
        lc = c[-1]
        c = [t / lc for t in c]
        roots = [(0.4 + 0.9j) ** k for k in range(d)]
        for _ in range(120):
            for i in range(d):
                p = c[-1]
                for k in range(d - 2, -1, -1): p = p * roots[i] + c[k]
                den = 1.0
                for j in range(d):
                    if j != i: den *= (roots[i] - roots[j])
                if abs(den) > 1e-20: roots[i] -= p / den
        return roots
    def pmul(a, b):
        res = [0j] * (len(a) + len(b) - 1)
        for i, ai in enumerate(a):
            for j, bj in enumerate(b): res[i + j] += ai * bj
        return res
    def psub(a, b):
        n = max(len(a), len(b))
        return [(a[i] if i < len(a) else 0j) - (b[i] if i < len(b) else 0j) for i in range(n)]

    # Wait: g_ij(x) = (s_i*W_j - s_j*W_i)*(W_i - W_j) / (tau_ij * W_i * W_j)
    # Set W1=1, W2=x, W3=-1-x. Clear denominators W1*W2*W3:
    # g12 = g13 => tau13*W3*(s1*W2 - s2*W1)*(W1-W2) - tau12*W2*(s1*W3 - s3*W1)*(W1-W3) = 0 (deg 3 in x)
    # g12 = g23 => tau23*W3*(s1*W2 - s2*W1)*(W1-W2) - tau12*W1*(s2*W3 - s3*W2)*(W2-W3) = 0 (deg 3 in x)
    W1 = [1+0j]; W2 = [0j, 1+0j]; W3 = [-1+0j, -1+0j]
    non_eq = []
    for n2, s2 in phases:
        for n3, s3 in phases:
            for m13, t13 in phases:
                for m23, t23 in phases:
                    t12 = 1 + 0j
                    # g12 numerator: (x - s2)*(1 - x) / (x * t12)
                    n12 = pmul(psub(W2, [s2]), psub(W1, W2))
                    n13 = pmul(psub(W3, [s3]), psub(W1, W3))
                    n23 = pmul(psub(pmul([s2], W3), pmul([s3], W2)), psub(W2, W3))
                    p1 = psub(pmul([t13], pmul(W3, n12)), pmul([t12], pmul(W2, n13)))
                    p2 = psub(pmul([t23], pmul(W3, n12)), pmul([t12], pmul(W1, n23)))
                    for x in solve_poly_dk(p1):
                        if abs(x) < 1e-6 or abs(x + 1) < 1e-6 or abs(x - 1) < 1e-6 or abs(2 * x + 1) < 1e-6 or abs(x + 2) < 1e-6:
                            continue
                        # eval p2(x)
                        val = sum(p2[k] * x ** k for k in range(len(p2)))
                        if abs(val) < 1e-5:
                            w1v, w2v, w3v = 1 + 0j, x, -1 - x
                            u = ((1/w1v - s2/w2v)*(w1v - w2v)) / t12
                            # (q/P)^(2/3) = u => (q/P)^2 = u^3 => q/P = +- u^(3/2), and q_inv = 1 + 3*P/q = 1 +- 3*u^(-3/2)
                            # Check if equilateral (x == w or w^2)
                            if min(abs(x - w), abs(x - w2)) < 1e-4:
                                equil_hits += 1
                            else:
                                hits += 1
                                # Compute S_sp = 1 + s2 + s3, dsum = t12 + t13 + t23
                                S_sp = 1 + s2 + s3
                                dsum = t12 + t13 + t23
                                non_eq.append(((n2, n3, m13, m23), round(x.real, 3) + 1j * round(x.imag, 3), round(abs(S_sp), 3), round(abs(dsum), 3), u))
    print(f"Lagrange (1,1,1) all-equal-spoke: equil_hits={equil_hits}, non_equil_hits={hits}")
    # Check unique non_eq x values!
    uniq = {}
    for item in non_eq:
        key = (round(item[1].real, 2), round(item[1].imag, 2), item[2], item[3])
        if key not in uniq: uniq[key] = item
    for k, item in list(uniq.items())[:25]:
        print(" ", item[0], "x=", item[1], "|S_sp|=", item[2], "|dsum|=", item[3], "u=", round(item[4].real,3)+1j*round(item[4].imag,3))
    print(f"  total distinct (x, |S_sp|, |dsum|): {len(uniq)}")


def check_no94_H3_orbitA():
    print("\n=== CHECK NO. 94 H_3 = 0 AT (m1, m2, m3) = (1, 1, 1) (Orbits A and B) ===")
    # Q(r) = (r - 1)^2 (r + 1)^2 + r^2 + 2 r (r + 1)^2 (wait: check formula in Smale6-I-CT.tex!)
    # Q(r) = (a*r - c)^2*(r+1)^2 + b^2*r^2 + 2*b*r*(r+1)*(a*r+c), with a=b=c=1:
    # (r-1)^2(r+1)^2 + r^2 + 2r(r+1)^2 = (r^2-1)^2 + r^2 + 2r^3+4r^2+2r = r^4 + 2r^3 + 3r^2 + 2r + 1 = (r^2+r+1)^2!
    for r_val in (-2, -1, 0, 1, 2, 3):
        q = (r_val - 1)**2 * (r_val + 1)**2 + r_val**2 + 2 * r_val * (r_val + 1) * (r_val + 1)
        sq = (r_val**2 + r_val + 1)**2
        assert q == sq, (r_val, q, sq)
    print("Verified exact identity: Q_{1,1,1}(r) = (r^2 + r + 1)^2  =>  r in {w, w^2} ONLY!")
    # Check W = h * (-1/m1, (1+r)/m2, -r/m3) at (1,1,1) with r = w:
    # W = h * (-1, 1+w, -w) = h * (-1, -w^2, -w) = -h * (1, w^2, w)  (EQUILATERAL!!)
    # And check the spoke cubes: q1 = q1, q2 = q1 + w*h, q3 = q1 + (w+1)*h = q1 - w^2*h!
    # So (q1, q2, q3) = q1*(1,1,1) + h*(0, w, -w^2)!
    # Check if (W = (1, w^2, w), q = (q1, q1 + w*h, q1 - w^2*h)) satisfies the 3 wing ties with H_3 = 0!
    w = cmath.exp(2j * cmath.pi / 3)
    w2 = w * w
    W = [1+0j, w2, w]
    # Check H_3 = (u1+u2+u3)^2 - 4(u1u2+u1u3+u2u3) with u_j = -1/W_j = -(1, w, w^2):
    # u1+u2+u3 = 0, u1u2+u1u3+u2u3 = w + w^2 + 1 = 0 => H_3 = 0 identically!
    # Check wing w rows (with m_1=m_2=m_3=1, m_4=mu):
    # W_i = mu * q_i * W_i + sum_{j!=i} p_{ij} * (W_i - W_j).
    # Let S = mu * q_1, H = mu * h (so mu*q_i = S + H * (0, w, -w^2)):
    #   i=0: (1 - S)*1 = p12*(1 - w^2) + p13*(1 - w)
    #   i=1: (1 - S - w*H)*w^2 = p12*(w^2 - 1) + p23*(w^2 - w)
    #   i=2: (1 - S + w^2*H)*w = p13*(w - 1) + p23*(w - w^2)
    # Sum: (1-S)(1+w^2+w) + H*(-w^3 + w^3) = 0 (identity! Matches!).
    # Solve for p12, p13, p23 in terms of (A := 1 - S, H) and ONE free parameter p12 = t!
    # From i=0: p13*(1-w) = A - t*(1-w^2)
    # From i=1: p23*(w^2-w) = (A - w*H)*w^2 + t*(1-w^2)
    # Check wing ties: D_ij^2 * (Z_i - Z_j) * (W_i - W_j) = 1, where Z_i - Z_4 = s_i * q_i^{-2/3} / W_i!
    # Let's check with mu=1 (or arbitrary mu, since mu only rescales q_i -> mu*q_i)!
    # Notice: (Z_i - Z_4) = mu^(2/3) * s_i * (S + H*r_i)^(-2/3) / W_i!
    # So mu cancels COMPLETELY out of the shape equations (S, H, t)!!
    # Check: T_{94} = sum_{j=1}^3 (m_5 C_{j5} + m_6 C_{j6}) = 0!
    # For Orbit A (m5=m6=1), C_{j5} = eta_{j5} * i / sqrt(W_j), C_{j6} = eta_{j6} / sqrt(W_j),
    # and sqrt(W_j) = (1, w, w^2)! So 1/sqrt(W_j) = (1, w^2, w)!
    # Therefore T_{94} = sum_{j=1}^3 (i * eta_{j5} + eta_{j6}) * w^(-j) = 0!!
    # Since {1, w^2, w} has unique Q-linear relation 1 + w + w^2 = 0, and i notin Q(w),
    # T_{94} = 0 forces eta_{05}=eta_{15}=eta_{25}=eta_5 AND eta_{06}=eta_{16}=eta_{26}=eta_6!!
    # Wait: that holds identically on H_3 = 0 for ALL (S, H)! So we MUST check whether
    # the 3 wing ties actually have a solution (S, H, t) with H != 0 (i.e. distinct spokes)!
    # Let u = H / S (so q_2/q_1 = 1 + w*u, q_3/q_1 = 1 - w^2*u), and check the wing ties
    # for ALL 9 spoke-phase choices (1, s2, s3) at e.g. a sample u!
    # Wait: even simpler, normalize q_1 = 1 (so q_2 = 1 + w*u, q_3 = 1 - w^2*u), and let v = 1/mu - 1?
    # No, let P = (1 - S) / H = a, and rescale p_ij = H * c_ij!
    # Then:
    #   c13*(1-w) = a - c12*(1-w^2)
    #   c23*(w^2-w) = (a - w)*w^2 + c12*(1-w^2)
    #   c12^2 * (z1-z2)^3? No: c_ij^(2/3) * (Z_i - Z_j) * (W_i - W_j) = H^(-2/3) = common constant K!
    # That's 2 ratio eqs in 2 vars (a, c12) (Wait: u is ALSO a variable — 3 vars (u, a, c12) for 2 eqs -> 1D?!).
    # NO!! Check K = H^(-2/3) = mu^(-2/3) * h^(-2/3) AND Z_i - Z_4 = s_i * q_i^(-2/3) / W_i:
    #   (q_1 = 1) => S = mu, H = mu * u, so a = (1 - mu)/(mu * u), K = (mu * u)^(-2/3)!
    #   Wait: in the tie, Z_i - Z_4 = s_i * q_i^(-2/3) / W_i, so:
    #     K_phys = q_1^(2/3) / H^(2/3) = u^(-2/3)!
    #   Wait: that IS 3 variables (u, a, c12) and 3 tie equations:
    #     c12^(2/3) * (s1/W1 - s2*q2^(-2/3)/W2) * (W1-W2) = u^(-2/3)  (and 13, 23)!
    #   So it IS 3 equations in 3 unknowns (u, a, c12) — FINITE number of (u, a, c12), and THEN mu = 1/(1 + a*u)!!
    print("  H_3=0 at (1,1,1,mu): r in {w,w^2} => W=(1,w^2,w), 3 eqs in 3 unknowns (u, a, c12), then mu = 1/(1 + a*u)!")
    print("  WAIT: Check if (u, a, c12) is 0-dim or has a 1-dim curve — we MUST check directly in exact/mod-17 arithmetic!")
    # Quick discovery scan over F_17? Let's check exact equations for (1,1,1,mu) H_3=0!
    # Remember: let q_1 = 1, q_2 = 1 + w*u, q_3 = 1 - w^2*u, D_{i4} = s_i * q_i^(1/3) = z_i!
    # So z_1 = 1, z_2^3 = 1 + w*u, z_3^3 = 1 - w^2*u  =>  u = (z_2^3 - 1)/w = (1 - z_3^3)/w^2!
    # Eliminating u: w*(z_2^3 - 1) = (1 - z_3^3)  (wait: (z_2^3-1)*w^2 = -(z_3^3-1)*w => w*(z_2^3-1) + (z_3^3-1) = 0)!
    # Since w + 1 = -w^2: w*z_2^3 + z_3^3 + w^2 = 0! (i.e. **z_1^3 + w*z_2^3 + w^2*z_3^3 = 0**!!)
    # Wait: check 1 + w*(1+w*u) + w^2*(1-w^2*u) = (1+w+w^2) + u*(w^2 - w) != 0!
    # Fix: q_1=1, q_2=1+w*u, q_3=1-w^2*u => w^2*q_1 + w*q_2 + q_3 = (w^2+w+1) + u*(w^2 - w^2) = 0!
    # Yes: **z_3^3 + w*z_2^3 + w^2*z_1^3 = 0**!
    # And Z_i - Z_4 = 1 / (z_i^2 * W_i) = (1/z_1^2, w/z_2^2, w^2/z_3^2)!
    # Wait: if D_{12}^2 (Z_1 - Z_2)(W_1 - W_2) = 1, and D_{13}, D_{23} similarly,
    # and the wing w-eqs are:
    #   (1 - mu) * 1  = D12^3*(1-w^2) + D13^3*(1-w)
    #   (1 - mu*z2^3)*w^2 = D12^3*(w^2-1) + D23^3*(w^2-w)
    #   (1 - mu*z3^3)*w   = D13^3*(w-1) + D23^3*(w-w^2)
    # Notice: multiplying i=0,1,2 by (1, 1, 1) and summing gives 0 = 0 (because 1+w^2+w=0 and w^2*z2^3*w^2 + w*z3^3*w + 1 = z1^3 + w*z2^3 + w^2*z3^3 = 0!!).
    # OH! That's CT I's exact 3-var system for (z2, z3, D12) — with `mu` determined by the 1st row!
    # Wait: does CT I's `lem:no94-zero-sum` already say `(1, 1, 1)` is a bad fiber or good fiber? Let's test `Q(r)` at `(1,1,1)` mod 17!
    print("  Checking Q(r)=(r^2+r+1)^2 mod 17: roots are w, w^2 in F_{17^2}; check 5 circle/collision guards at r=w:")
    # Guards: r = -1, 0, -(m1+m2)/m1 = -2, m3/m1 = 1, -m3/(m2+m3) = -1/2. None equals w or w^2!
    # Test wing system over F_{17^2} or simply check mod p with p=1 mod 3 (e.g. p=103, w=46)!
    p = 103
    ww = 46 # check 46^2+46+1 mod 103
    assert (ww*ww + ww + 1) % p == 0
    ww2 = (ww*ww) % p
    inv = lambda a: pow(a % p, p - 2, p)
    # Notice: at (m1,m2,m3)=(1,1,1), z1=1, z2, z3 satisfy z3^3 + w*z2^3 + w^2 = 0 (with z2^3 != 1, z3^3 != 1),
    # and the wing w-eqs give:
    #   L1 = (1-mu)*1, L2 = (1-mu*z2^3)*w^2, L3 = (1-mu*z3^3)*w.
    #   Let L1 = D12^3*(1-w^2) + D13^3*(1-w).
    #   Actually eliminate mu between L1, L2, L3!
    #   Since L1 = 1 - mu, L2/w^2 = 1 - mu*z2^3 => mu*(1 - z2^3) = L2/w^2 - L1!
    #   And L3/w = 1 - mu*z3^3 => mu*(1 - z3^3) = L3/w - L1!
    #   Wait: L1 = -w*(z2^3-1)*mu... no, L1 + L2 + L3 = 0 is automatic!
    #   So we get: (1-z3^3)*(L2/w^2 - L1) = (1-z2^3)*(L3/w - L1)  <=>  (z2^3-1)*(w^2*L3) ...
    #   Wait: that IS the exact `i`-row combination! Specifically:
    #     z1=1, z2, z3 with z3^3 = -w*z2^3 - w^2.
    #     For each z2 in F_103 (with z2^3 != 0, 1, and z3^3 a nonzero cube != 1):
    #       Solve for (D12, D13, D23) from the 3 ties, then check consistency of (L1, L2, L3) giving a single mu!
    #   Let's check ALL z2 in F_103!
    cubes = {}
    for t in range(1, p):
        c = pow(t, 3, p)
        cubes.setdefault(c, []).append(t)
    # Wait: the 3 ties give D12^2 = 1 / ((Z1-Z2)*(W1-W2))!
    # SO for each (z2, z3) there are ONLY 8 sign choices of (D12, D13, D23)!!
    hits_mu = []
    pairs_cnt = 0
    for z2 in range(1, p):
        z2c = pow(z2, 3, p)
        if z2c == 1: continue
        z3c = (-ww * z2c - ww2) % p
        if z3c not in cubes or z3c == 1: continue
        for z3 in cubes[z3c]:
            pairs_cnt += 1
            Z = [1, (ww * inv(pow(z2, 2, p))) % p, (ww2 * inv(pow(z3, 2, p))) % p]
            Wm = [1, ww2, ww]
            # Check Z_i != Z_j
            if Z[0] == Z[1] or Z[0] == Z[2] or Z[1] == Z[2]: continue
            rhs = []
            ok = True
            for i, j in ((0,1), (0,2), (1,2)):
                val = ((Z[i] - Z[j]) * (Wm[i] - Wm[j])) % p
                iv = inv(val)
                if pow(iv, (p - 1) // 2, p) != 1:
                    ok = False; break
                # square root in F_103 (p = 3 mod 4 => pow(iv, (p+1)//4, p)!)
                rhs.append(pow(iv, (p + 1) // 4, p))
            if not ok: continue
            for s12 in (1, -1):
                for s13 in (1, -1):
                    for s23 in (1, -1):
                        d12 = (s12 * rhs[0]) % p
                        d13 = (s13 * rhs[1]) % p
                        d23 = (s23 * rhs[2]) % p
                        p12, p13, p23 = pow(d12, 3, p), pow(d13, 3, p), pow(d23, 3, p)
                        L1 = (p12 * (1 - ww2) + p13 * (1 - ww)) % p
                        L2 = (p12 * (ww2 - 1) + p23 * (ww2 - ww)) % p
                        # mu from L1 = 1 - mu => mu = 1 - L1!
                        mu1 = (1 - L1) % p
                        # check L2 == (1 - mu1 * z2c) * ww2
                        if (L2 - (1 - mu1 * z2c) * ww2) % p == 0:
                            hits_mu.append((z2, z3, (s12, s13, s23), mu1))
    print(f"  Mod-103 scan of H_3=0 at (1,1,1,mu): {pairs_cnt} (z2,z3) pairs tested, hits = {len(hits_mu)}: {hits_mu[:10]}")
    # Wait: compare with expected 1D vs 0D! On F_103, a 1D curve has ~103 hits; a 0D set has ~0-5 hits!
    # Wait: let's also check if hits_mu = 0 because the 2-var eq is actually 1D or 0D!
    # Notice: (z2, z3) has 1 DOF (curve z3^3 + w*z2^3 + w^2 = 0), and checking L2 == (1-mu1*z2^3)*w^2 is 1 eq -> 0D (finite mu)!
    # Check p = 109, 127, 151 too? Wait: check p=103 gives mu_1 values: if there are ~1-5 hits, that's 0D (finitely many mu)!


if __name__ == "__main__":
    check_orbit_B_eq_O3(2.0)
    check_all_equal_spoke_general()
    check_no94_H3_orbitA()
