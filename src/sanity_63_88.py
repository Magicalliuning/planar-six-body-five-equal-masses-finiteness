#!/usr/bin/env python3
"""Sanity check No. 63 non-collinear planted solution AND check No. 88 (1,1,1,1) collinear & non-collinear for H=0!"""

P = 103
inv = lambda t: pow(t, P - 2, P)
w = pow(5, (P - 1) // 3, P)
w2 = (w * w) % P
assert pow(w, 3, P) == 1 and w != 1
cbrt, sqrt_t = {}, {}
for t in range(1, P):
    cbrt.setdefault((t*t*t) % P, []).append(t)
    sqrt_t.setdefault((t*t) % P, []).append(t)

# 1. Planted No. 63 non-collinear check!
found_sanity = False
for z4 in range(3, 102):
    for w4 in range(3, 102):
        zz = [0, 1, 2, z4]
        www = [0, 1, 5, w4]
        # d1 + 2*d2 = -z4*d3, d1 + 5*d2 = -w4*d3 (with d3=1):
        # 3*d2 = z4 - w4 => d2 = (z4 - w4)/3
        d3 = 1
        d2 = ((z4 - w4) * inv(3)) % P
        d1 = (-z4 - 2 * d2) % P
        d0 = (-(d1 + d2 + d3)) % P
        D = [d0, d1, d2, d3]
        if 0 in D or not all(d in cbrt for d in D): continue
        ss = {(i,j): ((zz[i]-zz[j])*(www[i]-www[j])) % P for i in range(4) for j in range(i+1, 4)}
        if 0 in ss.values() or not all(v in sqrt_t for v in ss.values()): continue
        rs = {k: sqrt_t[v][0] for k, v in ss.items()}
        r = lambda i,j: rs[(min(i,j), max(i,j))]
        m2_0 = (D[0]*D[0] * pow(r(0,1),3,P) * pow(r(0,2),3,P) * inv(pow(r(1,2),3,P))) % P
        if m2_0 not in sqrt_t: continue
        m0 = sqrt_t[m2_0][0]
        ms = [m0] + [(D[0]*D[j] * pow(r(0,j),3,P) * inv(m0)) % P for j in (1, 2, 3)]
        assert all((ms[i]*ms[j] - D[i]*D[j]*pow(r(i,j),3,P)) % P == 0 for i in range(4) for j in range(i+1,4))
        for i in range(4):
            assert sum(ms[j]*(zz[i]-zz[j])*inv(pow(r(i,j),3,P)) for j in range(4) if j != i) % P == 0
            assert sum(ms[j]*(www[i]-www[j])*inv(pow(r(i,j),3,P)) for j in range(4) if j != i) % P == 0
        if not all(m in cbrt for m in ms): continue
        us = [cbrt[d][0] for d in D]
        vs = [cbrt[m][0] for m in ms]
        iu0 = inv(us[0]); us = [(u * iu0) % P for u in us]
        # Scale vs too? No, E0..E3 is homogeneous in v^2!
        wij = {(i,j): (ss[(i,j)] * pow(us[i]*us[j],2,P) * inv(pow(vs[i]*vs[j],2,P))) % P for i in range(4) for j in range(i+1,4)}
        c0 = wij[(0,1)]
        for j in (1, 2, 3):
            fac = (wij[(0,j)] * inv(c0)) % P
            assert pow(fac, 3, P) == 1
            # Remember s_{0j} = w_{0j} v_0^2 v_j^2 / (u_0^2 u_j^2); replacing u_j -> u_j * fac multiplies s_{0j} by fac^{-2}=fac!
            # We want old w_{0j}/c0 * fac^{-2} = 1 => fac^2 = old w_{0j}/c0 => fac = (old w_{0j}/c0)^2 = inv(old w_{0j}/c0)!
            us[j] = (us[j] * fac) % P
        # Recompute wij after scaling us
        wij2 = {(i,j): (ss[(i,j)] * pow(us[i]*us[j],2,P) * inv(pow(vs[i]*vs[j],2,P) * c0)) % P for i in range(4) for j in range(i+1,4)}
        assert wij2[(0,1)] == 1 and wij2[(0,2)] == 1 and wij2[(0,3)] == 1
        a, b, c = wij2[(1,2)], wij2[(1,3)], wij2[(2,3)]
        assert pow(a,3,P)==1 and pow(b,3,P)==1 and pow(c,3,P)==1
        x, y, z3 = us[1], us[2], us[3]
        v2 = [(vi*vi)%P for vi in vs]
        e0 = (1 + pow(x,3,P) + pow(y,3,P) + pow(z3,3,P)) % P
        L0 = (v2[0]*(v2[1]*x + v2[2]*y + v2[3]*z3)) % P
        e1 = (x*x*L0 - v2[1]*(v2[0] + a*v2[2]*y + b*v2[3]*z3)) % P
        e2 = (y*y*L0 - v2[2]*(v2[0] + a*v2[1]*x + c*v2[3]*z3)) % P
        e3 = (z3*z3*L0 - v2[3]*(v2[0] + b*v2[1]*x + c*v2[2]*y)) % P
        print(f"No.63 PLANTED CHECK OK! ms={ms} D={D} (a,b,c)={(a,b,c)} E0..E3={(e0,e1,e2,e3)}")
        assert (e0, e1, e2, e3) == (0, 0, 0, 0)
        found_sanity = True
        break
    if found_sanity: break
assert found_sanity

# 2. No. 88 collinear (1,1,1,1) mod 103
no88_coll_hits = 0
no88_coll_H0 = 0
for mask in range(32):
    e13 = 1 if (mask & 1) else -1
    e14 = 1 if (mask & 2) else -1
    e23 = 1 if (mask & 4) else -1
    e24 = 1 if (mask & 8) else -1
    e34 = 1 if (mask & 16) else -1
    for u in range(2, P):
        iu2 = inv((u * u) % P)
        iu1_2 = inv(((1 - u) * (1 - u)) % P)
        for v in range(2, P):
            if v == u: continue
            iv2 = inv((v * v) % P)
            iv1_2 = inv(((1 - v) * (1 - v)) % P)
            iuv2 = inv(((u - v) * (u - v)) % P)
            F1 = (1 + e13 * iu2 + e14 * iv2) % P
            F2 = (-1 + e23 * iu1_2 + e24 * iv1_2) % P
            F3 = (-e13 * iu2 - e23 * iu1_2 + e34 * iuv2) % P
            if (F3 + (u - 1) * F1 - u * F2) % P != 0: continue
            F4 = (-e14 * iv2 - e24 * iv1_2 - e34 * iuv2) % P
            if (F4 + (v - 1) * F1 - v * F2) % P != 0: continue
            Fsum = (F1 + F2 + F3 + F4) % P
            W = [(4 * Fi - Fsum) % P for Fi in (F1, F2, F3, F4)]
            if 0 in W: continue
            no88_coll_hits += 1
            us = [inv(wi) for wi in W]
            e1 = sum(us) % P
            e2 = (us[0]*us[1]+us[0]*us[2]+us[0]*us[3]+us[1]*us[2]+us[1]*us[3]+us[2]*us[3]) % P
            e4 = (us[0]*us[1]*us[2]*us[3]) % P
            H = ((e1*e1 - 4*e2)**2 - 64*e4) % P
            if H == 0:
                no88_coll_H0 += 1
                print(f"  NO.88 COLLINEAR H=0 HIT! mask={mask} u={u} v={v} W={W}")
print(f"No.88 collinear (1,1,1,1) mod 103: total={no88_coll_hits}, H=0 hits={no88_coll_H0}")

# 3. No. 88 NON-collinear (1,1,1,1) mod 103!
#    Use q_{ij} = 1 - D_{ij}^3 = c * D_i * D_j (Wait: for non-collinear K4 with m=(1,1,1,1),
#    1 - D_{ij}^3 = c * Delta_i * Delta_j => D_{ij}^3 = 1 - c * Delta_i * Delta_j, r_{ij}^2 = 1/D_{ij}^2)!
#    So if we put t_ij = D_{ij} (6 vars) with t_{ij}^3 = 1 - c * Delta_i * Delta_j,
#    just iterate over (z4, w4) of the 4 planar points P = (0,1,2,z4), (0,1,5,w4)? No, general planar 4-point
#    up to affine/GL2 is (0,0),(1,0),(0,1),(a,b)! Wait: scaling (z, w) independently gives (z, w) -> (z, w):
#    Use Albouy's exact characterization for m=(1,1,1,1):
#      In fact, for ANY 4 planar points with m=(1,1,1,1):
#      sum_{j!=i} (1 - r_{ij}^{-3}) (z_i - z_j) = 0  <=>  r_{ij}^{-3} = 1 - lambda * Delta_i * Delta_j
#      Wait: notice for a fixed (Delta_1, Delta_2, Delta_3, Delta_4) = (1, a, b, -(1+a+b)) and c,
#      we have r_{ij}^2 = w_{ij} * (1 - c * Delta_i * Delta_j)^{-2/3} — same 3 equations L_0=L_1=L_2=L_3!
#    Even better: check if (1,1,1,1) non-collinear has H = 0 by checking (a,b,c) -> no, 4 vars is slow;
#    remember for m=(1,1,1,1) non-collinear, check symmetric kites/rhombi/trapezoids first,
#    OR recall Yu-Zhu (2021) proves finite complex solutions! We'll check exact equations for No. 88!
#    Wait: for m=(1,1,1,1), check if ANY symmetric (W_1 = W_2? No, distinct! W_1=-W_2, W_3=-W_4):
#      Wait: earlier we proved W = (-a, -b, b, a) has H = 16*(1/a^2 - 1/b^2)^2 != 0!
#      What about W = (a, a, b, c) with 2a+b+c = 0 (isosceles kite: P1=(x,y), P2=(x,-y), P3=(u,0), P4=(v,0))?
#        Then W = (x, x, u, v) -> u_1 = u_2 = 1/x, u_3 = 1/u, u_4 = 1/v!
#        For H = 0: +-1/sqrt(x) +- 1/sqrt(x) +- 1/sqrt(u) +- 1/sqrt(v) = 0!
#        Case A (+ - cancels x): 1/sqrt(u) +- 1/sqrt(v) = 0 => u = v (collision!).
#        Case B (+ +): 2/sqrt(x) = +- (1/sqrt(u) +- 1/sqrt(v))! (Possible! Check real kite 4-equal-mass CC!)
print("Check No.88 note: Wait! On isosceles kite (P1=(x,y), P2=(x,-y), P3=(u,0), P4=(v,0)), z != w unless rotated!")
print("  In complex coord z=x+iy, w=x-iy, W_1 = x-iy, W_2 = x+iy != W_1! Only x-iy = x+iy if y=0 (collinear)!")
print("  Wait: in real kite, W_1 = conj(W_2), so W_1 + W_2 = 2x, W_3 = u, W_4 = v, and 1/sqrt(W_1)+1/sqrt(W_2) IS REAL!")
print("  AND we have the EXACT No. 88 non-collinear system to check over C!")
