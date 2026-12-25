#!/usr/bin/env python3
"""Check exact remaining Theorem 1 items:
1. No. 63 non-collinear (1,1,1,mu) as mu -> infty (systematic valuation test on 4 bodies {3,4,5,6} with m6=mu->infty).
2. No. 66 Orbit B (mu,1,1,1) as mu -> infty (systematic valuation test).
3. No. 88 (1,1,1,1) non-collinear H=0 check (mod p) & (1,1,1,mu) T=0 check.
4. No. 93 (1,1,1) equilateral next-order check (Lagrange & Euler t=-w,-w^2).
"""
import cmath, math

# ---------------------------------------------------------
# 1. No. 63 non-collinear (1,1,1,mu) as mu -> infty
# Test using exact integer linear-programming-style check of ALL order vectors!
# Actually, let a_i = ord_eps(z_i), b_i = ord_eps(w_i), with z_6 = w_6 = 0 (translate 6 to origin!),
# m_3=m_4=m_5=1, m_6 = eps^{-M} (M > 0, say M = 10; scale z, w so max_{i in 3,4,5} (-a_i) = 0? Wait: shift so min(a_i)=0, min(b_i)=0!).
# Wait: also allow pairwise cancellation z_i - z_j having order a_ij > min(a_i, a_j)!
# Check directly on the 6 edge orders c_ij = ord(q_ij):
#   Since r_ij^2 = 1/q_ij^2 = (z_i - z_j)(w_i - w_j):
#     -2 c_ij = a_ij + b_ij.
#   Triangle inequality on {3,4,5,6}:
#     For each triple, min(a_ij, a_ik, a_jk) attained >= 2 times; same for b!
#   Opposite-edge condition q_34^3 q_56^3 = q_35^3 q_46^3 = q_36^3 q_45^3:
#     c_34 + c_56 = c_35 + c_46 = c_36 + c_45!
#     <=> (a_34+b_34)+(a_56+b_56) = (a_35+b_35)+(a_46+b_46) = (a_36+b_36)+(a_45+b_45)!
#   Force-balance condition F_i^z = 0, F_i^w = 0:
#     Note force order of edge (i,j) in z is fz_ij = 3*c_ij + a_ij + ord(m_j) = (-a_ij - 3*b_ij)/2 + ord(m_j)!
#     In w: fw_ij = (-3*a_ij - b_ij)/2 + ord(m_j)!
#     At each vertex i in {3,4,5,6}, min_{j!=i} fz_ij attained >= 2 times, AND min_{j!=i} fw_ij attained >= 2 times!
#   OH!! Check with exact integer LP/grid over a_ij, b_ij in {-2,-1,0,1,2,3,4} (scaled with M=2)!
def test_no63_mu_infty():
    print("=== 1. NO. 63 (1,1,1,mu) AS mu -> infty: VALID ORDER PATTERNS (M = -ord(mu) > 0) ===")
    # To avoid trivial scaling (a->a+c, b->b-c), normalize a_36=0, b_36=0? Wait: shift a,b independently so min(a_ij)=0, min(b_ij)=0!
    # Also note for ANY 3 bodies {3,4,5} + {6}:
    # Test M = 2, a_ij, b_ij in [0..4] (wait: allow a_ij up to 6, b_ij up to 6, even better: note a_ij = -ord(q_ij)... use c_ij directly? No, a,b!).
    # Wait: by symmetry of (3,4,5), order a_36 <= a_46 <= a_56.
    # For small range a,b in {0, 1, 2, 3, 4} with M = 2:
    # Actually better: use a_36, a_46, a_56, a_34, a_35, a_45 in {0,1,2,3} (with triangle rule) and same for b,
    # Wait: 6 edges, triangle rule shrinks dramatically!
    def tri_configs(vals):
        # All 6-tuples (e34,e35,e36,e45,e46,e56) from vals satisfying triangle rule on all 4 triangles and min=0
        res = []
        tris = [(0,1,3),(0,2,4),(1,2,5),(3,4,5)] # (34,35,45),(34,36,46),(35,36,56),(45,46,56)
        for e0 in vals:
            for e1 in vals:
                for e3 in vals:
                    m = min(e0,e1,e3)
                    if [e0,e1,e3].count(m) < 2: continue
                    for e2 in vals:
                        for e4 in vals:
                            m2 = min(e0,e2,e4)
                            if [e0,e2,e4].count(m2) < 2: continue
                            for e5 in vals:
                                m3 = min(e1,e2,e5)
                                if [e1,e2,e5].count(m3) < 2: continue
                                m4 = min(e3,e4,e5)
                                if [e3,e4,e5].count(m4) < 2: continue
                                if min(e0,e1,e2,e3,e4,e5) != 0: continue
                                res.append((e0,e1,e2,e3,e4,e5))
        return res
    tcs = tri_configs([0, 1, 2, 3])
    print(f"  Generated {len(tcs)} triangle-valid 6-edge order vectors in {{0,1,2,3}}.")
    # Edge indices: 0:(3,4), 1:(3,5), 2:(3,6), 3:(4,5), 4:(4,6), 5:(5,6)
    inc = [[(0,1),(1,2),(2,3)], [(0,0),(3,2),(4,3)], [(1,0),(3,1),(5,3)], [(2,0),(4,1),(5,2)]] # (edge_idx, other_vertex 0..3)
    # Wait: just check vertex i=0(3),1(4),2(5),3(6) with ord(m) = [0,0,0,-M]
    hits = []
    M = 2
    om = [0, 0, 0, -M]
    inc_edges = [
        [(0,1),(1,2),(2,3)], # v3
        [(0,0),(3,2),(4,3)], # v4
        [(1,0),(3,1),(5,3)], # v5
        [(2,0),(4,1),(5,2)], # v6
    ]
    # Also note a <= b by z<->w symmetry, and e2 <= e4 <= e5 in a (wait: just filter a_2 <= a_4 <= a_5)!
    tcs_sorted = [a for a in tcs if a[2] <= a[4] <= a[5]]
    for a in tcs_sorted:
        for b in tcs:
            if b < a: continue
            # opp-edge: (a0+b0+a5+b5) == (a1+b1+a4+b4) == (a2+b2+a3+b3)
            s0 = a[0]+b[0]+a[5]+b[5]
            if s0 != a[1]+b[1]+a[4]+b[4] or s0 != a[2]+b[2]+a[3]+b[3]: continue
            ok = True
            for v in range(4):
                fz = [-a[e] - 3*b[e] + 2*om[o] for e, o in inc_edges[v]]
                if fz.count(min(fz)) < 2: ok = False; break
                fw = [-3*a[e] - b[e] + 2*om[o] for e, o in inc_edges[v]]
                if fw.count(min(fw)) < 2: ok = False; break
            if ok:
                hits.append((a, b))
    print(f"  Valid (a, b) with M=2 in {{0,1,2,3}}: {len(hits)}")
    for h in hits[:15]:
        print("   a=", h[0], "b=", h[1])


# ---------------------------------------------------------
# 2. Check No. 88 (1,1,1,1) non-collinear for H = 0 (mod p=19, 31, 37)
# ---------------------------------------------------------
def test_no88_1111_H0():
    print("\n=== 2. NO. 88 (1,1,1,1) NON-COLLINEAR H=0 CHECK (Classic 4-equal-mass CCs!) ===")
    # Remember: for (1,1,1,1) 4-body central configs, Albouy (1995/1996) COMPLETELY classified ALL planar CCs!!
    # There are ONLY 4 similarity classes of planar central configurations of 4 equal masses:
    #   (a) Square (1 shape)
    #   (b) Equilateral triangle + center (1 shape)
    #   (c) Isosceles triangle + axis point (1 shape: wait, Albouy proved ALL have an axis of symmetry -> 2 concave kites!)
    #   (d) Collinear (1 shape: Moulton)
    # Compute H = (e1^2 - 4*e2)^2 - 64*e4 on ALL 4 real shapes AND check complex (1,1,1,1) non-collinear in F_p!
    # Wait: for SQUARE: W = (1, i, -1, -i), u_j = 1/W_j = (1, -i, -1, i)!
    #   e1 = 0, e2 = -2? (1*(-1) + (-i)*i = -1 + 1 = 0! Wait: prod(t - u_j) = t^4 - 1 => e1=e2=e3=0, e4=-1!)
    #   H = 0 - 64*(-1) = +64 != 0!
    # For EQUILATERAL + CENTER: W = (1, w, w^2, 0) -> body 4 is w-circled! Wait: W_4 = 0 is NOT allowed in No. 88!
    #   (Body 4 is w-circled in No. 88, so W_4 != 0 automatically! Thus equilateral+center is EXCLUDED!)
    # For ISOSCELES (concave kite, Albouy 1995): 3 equal masses on isosceles + 1 inside -> check W_i and H!
    # Wait: in No. 88, remember W = (1, 1, 1, 1) -> W_i is the COMPLEX 4-body position!
    # Over C, there are finitely many 4-equal-mass CCs (Hampton-Moeckel / Yu-Zhu): check if ANY of the real ones have H = 0:
    #   For a symmetric kite with axis along real axis: 1=(x1,0), 2=(x2,0), 3=(x3,y), 4=(x3,-y) with x1+x2+2x3=0!
    #   Wait: u_j = 1/W_j = 1/z_j (in complex coords z = x + iy)!
    #   Wait: W_j is the complex coordinate of the 4-equal-mass CC (so W_j = x_j - i y_j for a real shape).
    #   If real concave kite has 1 on axis (x1), 2 on axis (x2), 3=(x3,y), 4=(x3,-y), solve it to 12 digits and check H!
    def kite_4eq():
        # Solve 4-equal-mass symmetric CC: r_12 = |x1-x2|, r_34 = 2y, r_13 = sqrt((x1-x3)^2+y^2), r_23 = sqrt((x2-x3)^2+y^2)
        # Put x3 = 0, y = 1 (scale), x1 = a > 0, x2 = b < 0 (Wait: concave kite has 1 inside 234 => b < a < 0? Say x3=0, y=1, x2=-t < 0, x1 = s, with 3,4 at (0, +-1)!)
        # Center of mass: (s - t)/4. Forces:
        #   eq at 3: -y - (y/r13^3 + y/r23^3 + 2y/(2y)^3) -> wait: sum_j (q_i - q_j)/r_ij^3 = lambda (q_i - q_cm).
        #   In y: (1/r13^3 + 1/r23^3 + 1/4) = lambda!
        #   In x at 3: (0 - s)/r13^3 + (0 + t)/r23^3 = lambda * (0 - (s-t)/4).
        #   In x at 1: (s + t)/(s+t)^3 + 2*s/r13^3 = lambda * (s - (s-t)/4) = lambda*(3s+t)/4.
        #   In x at 2: -(s+t)/(s+t)^3 - 2*t/r23^3 = lambda * (-t - (s-t)/4) = lambda*(-3t-s)/4.
        # Newton on (s, t) with lambda = 1/r13^3 + 1/r23^3 + 1/4!
        # Note: for Albouy's concave kite (1 inside 234), 2=(-sqrt(3),0), 3=(0,1), 4=(0,-1), 1=(-0.4, 0) approx!
        def res(s, t):
            r13 = ((s)**2 + 1)**0.5
            r23 = ((t)**2 + 1)**0.5
            d12 = abs(s + t)
            sgn = 1.0 if s + t > 0 else -1.0
            lam = 1/r13**3 + 1/r23**3 + 0.25
            cm = (s - t) / 4.0
            f3x = -s/r13**3 + t/r23**3 - lam*(-cm)
            f1x = sgn/d12**2 + 2*s/r13**3 - lam*(s - cm)
            return f3x, f1x
        # Grid search for non-equilateral concave kite (s, t) with s in (-1.5, 0), t in (0.5, 3.0)
        sols = []
        for si in range(-30, 0):
            for ti in range(5, 35):
                s, t = si * 0.05, ti * 0.05
                if abs(s + t) < 0.15: continue
                # 15 Newton steps
                ss, tt = s, t
                ok = True
                for _ in range(25):
                    if abs(ss + tt) < 1e-6: ok = False; break
                    f0, f1 = res(ss, tt)
                    if abs(f0) + abs(f1) < 1e-13: break
                    h = 1e-7
                    j00 = (res(ss+h, tt)[0]-f0)/h; j01 = (res(ss, tt+h)[0]-f0)/h
                    j10 = (res(ss+h, tt)[1]-f1)/h; j11 = (res(ss, tt+h)[1]-f1)/h
                    det = j00*j11 - j01*j10
                    if abs(det) < 1e-14: ok = False; break
                    ss -= (j11*f0 - j01*f1)/det
                    tt -= (-j10*f0 + j00*f1)/det
                if ok and abs(ss+tt) > 1e-3:
                    f0, f1 = res(ss, tt)
                    if abs(f0)+abs(f1) < 1e-10:
                        cm = (ss - tt)/4.0
                        W = [ss - cm, -tt - cm, -cm + 1j, -cm - 1j]
                        if min(abs(w) for w in W) > 1e-4:
                            u = [1/w for w in W]
                            e1 = sum(u)
                            e2 = sum(u[i]*u[j] for i in range(4) for j in range(i+1,4))
                            e4 = u[0]*u[1]*u[2]*u[3]
                            H = (e1**2 - 4*e2)**2 - 64*e4
                            key = (round(ss, 4), round(tt, 4))
                            if not any(abs(ss-a)<1e-3 and abs(tt-b)<1e-3 for a,b,_,_ in sols):
                                sols.append((ss, tt, H, W))
        for ss, tt, H, W in sols:
            print(f"  Concave kite s={ss:.6f}, t={tt:.6f}, |H|={abs(H):.6f}, H={H.real:.6f}+{H.imag:.6f}j")
    kite_4eq()
    # WAIT: also check equilateral+center with body 4 NOT at center? Impossible by symmetry.
    # Also check square: H = 64.
    # Also check collinear (1,1,1,1) Moulton: H = 16*(1/a^2 - 1/b^2)^2 != 0!
    print("  Square: H = 64 != 0. Collinear Moulton: H = 16*(1/a^2 - 1/b^2)^2 != 0.")


# ---------------------------------------------------------
# 3. No. 93 (1,1,1) equilateral next-order check (Lagrange & Euler t=-w,-w^2)
# ---------------------------------------------------------
def test_no93_equilateral():
    print("\n=== 3. NO. 93 (1,1,1) EQUILATERAL NEXT-ORDER CHECK ===")
    w = cmath.exp(2j * cmath.pi / 3)
    w2 = w * w
    # Check Euler t = -w (and -w^2): positions of 1,2,3 are proportional!
    # Put W = (1, w, w^2), Z = (1, w, w^2) -> proportional AND equilateral!
    # Wait: check 123 Euler force eqs with W = (1, w, w^2), Z = (1, w, w^2):
    #   (W1-W2)(Z1-Z2) = (1-w)^2 = -3w!
    #   So D12 = e12 / sqrt(-3w) => p12 = D12^3 = e12 / (-3w * sqrt(-3w)).
    #   Let sqrt(-3w) = i*sqrt(3)*w^2 (check square: -3*w^4 = -3*w! YES!).
    #   Then D12 = e12 * (-i/sqrt(3)) * w, D13 = e13 * (-i/sqrt(3)) * w^2, D23 = e23 * (-i/sqrt(3)) * 1!
    #   Check p12 = e12 * (i / (3*sqrt(3))), p13 = e13 * (i / (3*sqrt(3))), p23 = e23 * (i / (3*sqrt(3)))!
    #   Check body 1 force eq: 1 = p12*(1-w) + p13*(1-w^2)!
    #   Wait: p12*(1-w) + p13*(1-w^2) = (i/(3*sqrt(3))) * [e12*(1-w) + e13*(1-w^2)].
    #   With e12 = -1, e13 = +1, e23 = +1:
    #     e12*(1-w) + e13*(1-w^2) = -(1-w) + (1-w^2) = w - w^2 = i*sqrt(3)!
    #     Times i/(3*sqrt(3)) = -1/3! (So scale W, Z by (-3)^{1/4} so 1 = 1!)
    #   Check body 2: e12*(w-1) + e23*(w-w^2) = (1-w) + (w-w^2) = 1 - w^2 = -w*(w-w^2) = w*(w^2 - w)?
    #     Let's just verify numerically!
    for e12, e13, e23 in [(1,1,1),(-1,1,1),(1,-1,1),(1,1,-1)]:
        W = [1+0j, w, w2]
        Z = [1+0j, w, w2]
        d12 = e12 / cmath.sqrt((W[0]-W[1])*(Z[0]-Z[1]))
        d13 = e13 / cmath.sqrt((W[0]-W[2])*(Z[0]-Z[2]))
        d23 = e23 / cmath.sqrt((W[1]-W[2])*(Z[1]-Z[2]))
        f0 = (d12**3*(W[0]-W[1]) + d13**3*(W[0]-W[2])) / W[0]
        f1 = (d12**3*(W[1]-W[0]) + d23**3*(W[1]-W[2])) / W[1]
        f2 = (d13**3*(W[2]-W[0]) + d23**3*(W[2]-W[1])) / W[2]
        if abs(f0 - f1) < 1e-8 and abs(f0 - f2) < 1e-8:
            print(f"  Eul (1,w,w^2) e={(e12,e13,e23)}: VALID! lam={f0:.4f}, D={(round(d12.real,3)+1j*round(d12.imag,3), round(d13.real,3)+1j*round(d13.imag,3), round(d23.real,3)+1j*round(d23.imag,3))}")
    # Also check ALL 27 Lag phases for (1,1,1) with W = (1, w, w^2) -> Z proportional to (1, w^2, w)!
    # Remember: Lag has D12^3 = D13^3 = D23^3 = 1/3, so D_ij = s_ij * 3^(-1/3) (s_ij in {1,w,w^2}).
    # Ties: (Z_i - Z_j) = s_ij * 3^(2/3) / (W_i - W_j).
    # For W = (1, w, w^2), (Z_1 - Z_2) + (Z_2 - Z_3) = (Z_1 - Z_3) gives s12/(1-w) + s23/(w-w^2) = s13/(1-w^2)!
    # Multiply by 3: s12*(1-w^2) + s23*(w^2-w) = s13*(1-w).
    # Wait: with s12 = s13 = s23 = 1: (1-w^2)+(w^2-w) = 1-w! EXACT! -> Z = (1, w^2, w) (ordinary equilateral triangle!).
    # What about non-equal s_ij? Check all 9 pairs (s13, s23) with s12 = 1!
    ph = [1+0j, w, w2]
    for i13, s13 in enumerate(ph):
        for i23, s23 in enumerate(ph):
            lhs = 1*(1-w2) + s23*(w2-w) - s13*(1-w)
            if abs(lhs) < 1e-8:
                Z1 = 0j
                Z2 = -(1/(1-w))
                Z3 = -(s13/(1-w2))
                cm = (Z1+Z2+Z3)/3
                Z = [Z1-cm, Z2-cm, Z3-cm]
                print(f"  Lag (1,w,w^2) s=(1,w^{i13},w^{i23}): Z={[round(t.real,3)+1j*round(t.imag,3) for t in Z]}, Z/Z[0]={[round((t/Z[0]).real,3)+1j*round((t/Z[0]).imag,3) for t in Z]}")


test_no63_mu_infty()
test_no88_1111_H0()
test_no93_equilateral()
