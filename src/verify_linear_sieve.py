#!/usr/bin/env python3
"""Independent exact mass-balance sieve on all 117 zw-diagrams for (1,1,1,1,1,mu).

For every diagram in diagrams_117.json:
1. Identify maximal isolated single strokes (a z-stroke u-v with u,v both z-circled
   and no other z-stroke incident to u or v, and not part of a triangle).
   By Rule 1a/1b/1c + Est 2: z_u, z_v ~ eps^{-2}, w_u - w_v ~ eps^2, and
   m_u z_u + m_v z_v = o(eps^{-2})  =>  z_u / z_v -> -m_v / m_u.
2. Identify opposite-colour clustering: whenever u, v are connected by a w-stroke
   (or a path of w-strokes), Estimate 2 gives z_{uv} <= O(eps) << eps^{-2},
   so if u, v are z-circled, z_u / z_v -> +1!
   (Wait: careful! If u-v is a w-stroke and u,v are z-circled, z_{uv} <= eps << eps^{-2},
    so z_u / z_v -> 1! Even if u is NOT z-circled, z_{uv} = o(eps^{-2}), so u and v
    share the same leading eps^{-2} z-coordinate!)
3. Therefore, on each z-component of the w-graph (w-clusters), z_i has a single
   leading value Z_C (at scale eps^{-2})! Every isolated z-stroke u-v joining
   z-circled clusters C(u) and C(v) forces:
       m_u Z_{C(u)} + m_v Z_{C(v)} = 0  (with Z_C != 0!).
   If this linear homogeneous system in (Z_C)_{C z-circled} forces Z_C = 0 for some
   z-circled cluster C, OR forces a ratio Z_A/Z_B = -m_v/m_u = -m_v'/m_u' that fails
   for all mu != 1 (or all mu > 0), the diagram is KILLED INDEPENDENTLY!
4. Same symmetrically with z <-> w!
5. Also note: what about an isolated z-stroke where ONLY ONE end is z-circled? No,
   Rule 1c says if u is z-circled and v is not, m_u z_u = o(eps^{-2}) => impossible!
   So an isolated z-stroke has BOTH ends z-circled (if neither has another z-stroke).
"""
import json
import pathlib
from fractions import Fraction

ROOT = pathlib.Path(__file__).resolve().parent.parent
DIAGS = json.loads((ROOT / "data" / "diagrams_117.json").read_text())

def union_find_comps(n, edges):
    parent = list(range(n))
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for u, v in edges:
        ru, rv = find(u), find(v)
        if ru != rv: parent[ru] = rv
    comps = {}
    for i in range(n):
        comps.setdefault(find(i), []).append(i)
    return [find(i) for i in range(n)], list(comps.values())

def check_color(Z, W, mu_idx):
    """Check leading-order z-balance equations (where w-edges identify z-coordinates).
    Returns: ('OK', constraints), ('DEAD_ALL', reason), or ('ONLY_MU_1', reason).
    Wait: handle mu symbolically! A relation m_u Z_a + m_v Z_b = 0 gives a ratio Z_a/Z_b = -m_v/m_u.
    Encode each ratio as a Laurent exponent of mu: (sign, exp) representing sign * mu^exp,
    since every m_i is either 1 (exp=0) or mu (exp=1)!
    For a positive mass vector, Z_a = (sign * mu^exp) * Z_b where sign = -1 and exp in {-1, 0, 1}.
    Wait: we can also track a graph on z-circled w-clusters with multiplicative edge weights
    (sign, exp) in {+1, -1} x Z!
    Wait: around any cycle in this ratio graph, the product of edge weights MUST be (+1, 0)!
      - If product sign == -1: DEAD_ALL (positive masses impossible, even mu=1)!
      - If product sign == +1 and product exp != 0: ONLY_MU_1 (forces mu^exp = 1 => mu = 1)!
    PLUS: any self-loop (isolated z-stroke inside ONE w-cluster, e.g., a zw-edge or
    a z-stroke between two vertices connected by a w-path) gives (m_u + m_v) Z_a = 0 => DEAD_ALL!
    """
    n = 6
    w_edges = [(i, j) for i in range(n) for j in range(i + 1, n) if W[i][j]]
    # CAUTION: A w-edge gives z_{ij} <= eps << eps^{-2}, so ALL vertices in the same
    # connected component of the w-graph have the SAME leading eps^{-2} z-coordinate!
    cid, comps = union_find_comps(n, w_edges)
    # Check which clusters are z-circled (by Circling Method, either all or none of a w-comp).
    z_circled_comps = set()
    for c in comps:
        if any(Z[i][i] for i in c):
            assert all(Z[i][i] for i in c), "Circling violation!"
            z_circled_comps.add(cid[c[0]])

    # Also find isolated z-components of size 2 (single z-stroke u-v, no other z-strokes on u,v).
    z_edges = [(i, j) for i in range(n) for j in range(i + 1, n) if Z[i][j]]
    z_adj = {i: [] for i in range(n)}
    for u, v in z_edges:
        z_adj[u].append(v)
        z_adj[v].append(u)

    # Ratios between z-circled clusters: list of (ca, cb, sign, exp_of_mu) meaning Z_ca = sign * mu^exp * Z_cb
    # Note: m_u Z_{cid[u]} + m_v Z_{cid[v]} = 0  =>  Z_{cid[u]} / Z_{cid[v]} = -m_v / m_u
    # In addition, if an isolated z-component has 2 vertices where one is z-circled and one is not: DEAD_ALL!
    def m_exp(i):
        return 1 if i == mu_idx else 0

    ratios = []
    # 1. Isolated z-edges
    for u, v in z_edges:
        if len(z_adj[u]) == 1 and len(z_adj[v]) == 1:
            cu, cv = cid[u], cid[v]
            in_u, in_v = cu in z_circled_comps, cv in z_circled_comps
            if in_u != in_v:
                return "DEAD_ALL", f"isolated z-edge ({u+1},{v+1}) one-sided circle"
            if in_u and in_v:
                if cu == cv:
                    return "DEAD_ALL", f"isolated z-edge ({u+1},{v+1}) inside same w-cluster"
                ratios.append((cu, cv, -1, m_exp(v) - m_exp(u), f"z({u+1},{v+1})"))
    # 2. Check ANY isolated z-component whose vertices ALL lie in the same w-cluster
    #    and are z-circled: sum_{i in S} m_i z_i = o(eps^{-2}) => (sum m_i) Z_C = 0 => DEAD_ALL!
    _, z_comps = union_find_comps(n, z_edges)
    for zc in z_comps:
        if all(Z[i][i] for i in zc):
            cids = {cid[i] for i in zc}
            if len(cids) == 1:
                return "DEAD_ALL", f"z-circled z-comp {[i+1 for i in zc]} in single w-cluster"
        # Also: if an isolated z-component has vertices lying in EXACTLY TWO w-clusters A, B
        # (both z-circled!), then sum_{i in zc cap A} m_i Z_A + sum_{i in zc cap B} m_i Z_B = 0!
        # That gives Z_A / Z_B = -(sum_{B} m_i) / (sum_{A} m_i)!
    # Keep track of exact general linear sums (sum_{i in zc cap C} m_i) Z_C = 0 for all z-circled zc
    # spanning exactly 2 w-clusters (Wait: even non-circled vertices contribute o(eps^{-2}), so
    # ONLY z-circled vertices of zc contribute at eps^{-2}!).
    # Wait: if a z-component contains a NON-z-circled vertex, its z_i is o(eps^{-2}), so
    # sum_{i in zc, z-circled} m_i Z_{cid[i]} = 0 STILL HOLDS for EVERY isolated z-component zc!!
    two_cluster_eqs = []
    for zc in z_comps:
        by_c = {}
        for i in zc:
            if Z[i][i]:
                by_c.setdefault(cid[i], []).append(i)
        if not by_c:
            continue
        if len(by_c) == 1:
            return "DEAD_ALL", f"z-comp {[i+1 for i in zc]} has single z-circled w-cluster"
        if len(by_c) == 2:
            (ca, la), (cb, lb) = list(by_c.items())
            # (cnt_a0 + cnt_a1*mu) Z_ca + (cnt_b0 + cnt_b1*mu) Z_cb = 0
            a0 = sum(1 for i in la if i != mu_idx)
            a1 = sum(1 for i in la if i == mu_idx)
            b0 = sum(1 for i in lb if i != mu_idx)
            b1 = sum(1 for i in lb if i == mu_idx)
            two_cluster_eqs.append((ca, cb, (a0, a1), (b0, b1), f"zcomp{[i+1 for i in zc]}"))

    # Also check exact compatibility of two_cluster_eqs via rational functions in mu!
    # Propagate Z_c = (num_poly, den_poly) relative to a root of each connected component of cluster graph.
    def pmul(p, q):
        # tuples (c0, c1, ...)
        out = [0] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                out[i + j] += a * b
        while out and out[-1] == 0: out.pop()
        return tuple(out)
    def psub(p, q):
        n = max(len(p), len(q))
        out = [0] * n
        for i, a in enumerate(p): out[i] += a
        for i, b in enumerate(q): out[i] -= b
        while out and out[-1] == 0: out.pop()
        return tuple(out)
    def ptrim(p):
        p = list(p)
        while p and p[-1] == 0: p.pop()
        return tuple(p)

    # Represent edge ca <-> cb as Z_ca / Z_cb = -(b0 + b1*mu)/(a0 + a1*mu)
    adj = {c: [] for c in z_circled_comps}
    for ca, cb, A, B, lbl in two_cluster_eqs:
        A, B = ptrim(A), ptrim(B)
        adj[ca].append((cb, tuple(-x for x in B), A, lbl))
        adj[cb].append((ca, tuple(-x for x in A), B, lbl))

    val = {}
    forced_polys = []
    for root in sorted(z_circled_comps):
        if root in val: continue
        val[root] = ((1,), (1,))
        stack = [root]
        while stack:
            u = stack.pop()
            nu, du = val[u]
            for v, fnum, fden, lbl in adj[u]:
                # Z_v = Z_u * fden / fnum  (since Z_u / Z_v = fnum / fden)
                nv = pmul(nu, fden)
                dv = pmul(du, fnum)
                if v not in val:
                    val[v] = (nv, dv)
                    stack.append(v)
                else:
                    nv0, dv0 = val[v]
                    diff = psub(pmul(nv, dv0), pmul(nv0, dv))
                    if diff:
                        # Check if diff has any positive real root!
                        forced_polys.append((diff, lbl))
    if forced_polys:
        # Intersect positive root sets! Check if all have NO positive root or ONLY mu=1!
        def has_pos_root(p):
            p = list(p)
            while p and p[0] == 0: p = p[1:]
            if len(p) <= 1: return False
            # all coefficients same sign?
            nz = [c for c in p if c != 0]
            if all(c > 0 for c in nz) or all(c < 0 for c in nz): return False
            return True
        def only_mu_1(p):
            p = list(p)
            while p and p[0] == 0: p = p[1:]
            # exact check: divide out (mu-1) repeatedly, check remaining has no sign change
            # (or degree <= 2!)
            def ev(poly, r):
                s = Fraction(0)
                for c in reversed(poly): s = s * r + c
                return s
            while len(p) > 1 and ev(p, Fraction(1)) == 0:
                q = []
                cur = 0
                for c in reversed(p):
                    cur = cur + c
                    q.append(cur)
                q.pop()
                q.reverse()
                p = q
            return not has_pos_root(p)
        any_dead = False
        any_only1 = False
        for diff, lbl in forced_polys:
            if not has_pos_root(diff):
                return "DEAD_ALL", f"poly {diff} ({lbl})"
            if only_mu_1(diff):
                any_only1 = (diff, lbl)
        if any_only1:
            return "ONLY_MU_1", f"poly {any_only1[0]} ({any_only1[1]})"
        return "FINITE_MU", f"polys {[d for d,_ in forced_polys]}"
    # Also check 3+ cluster z-components? If all Z_c in a 3-cluster eq have known ratios...
    return "OK", []

def main():
    cc_surviving = {7,9,11,12,13,14,15,16,17,18,19,27,28,29,30,43,46,47,48,58,62,76,
                    101,102,103,104,106,107,108,110,114,115,117}
    d_new = {8,63,66,88,93,94,98}
    all40 = sorted(cc_surviving | d_new)
    print("=== INDEPENDENT LEADING-ORDER MASS-BALANCE SIEVE ON ALL 117 DIAGRAMS ===")
    print("(mu = m_k for k=1..6; checks BOTH z-color and w-color cluster balances)\n")
    killed_all = []
    killed_except_1 = []
    finite_mu = []
    surv_40 = []
    for did in range(1, 118):
        d = DIAGS[str(did)]
        Z, W = d["Z"], d["W"]
        statuses = []
        for k in range(6):
            sz, rz = check_color(Z, W, k)
            sw, rw = check_color(W, Z, k)
            # Combine: strongest elimination wins
            rank = {"DEAD_ALL": 3, "ONLY_MU_1": 2, "FINITE_MU": 1, "OK": 0}
            if rank[sz] >= rank[sw]:
                statuses.append((sz, rz))
            else:
                statuses.append((sw, rw))
        if all(s == "DEAD_ALL" for s, _ in statuses):
            killed_all.append(did)
        elif all(s in ("DEAD_ALL", "ONLY_MU_1") for s, _ in statuses):
            killed_except_1.append(did)
        elif all(s != "OK" for s, _ in statuses):
            finite_mu.append((did, statuses))
        if did in all40:
            tag = "OK"
            if did in killed_all: tag = "DEAD_ALL"
            elif did in killed_except_1: tag = "ONLY_MU_1"
            elif any(x[0] == did for x in finite_mu): tag = "FINITE_MU"
            ok_ks = [k + 1 for k, (s, _) in enumerate(statuses) if s == "OK"]
            print(f"No.{did:3d} [{'D_new' if did in d_new else 'D_CC ':5s}]: {tag:10s} | ok_mu_pos={ok_ks} | {[s for s,_ in statuses]}")
            if tag == "OK":
                surv_40.append((did, ok_ks))
    print(f"\nAcross ALL 117 diagrams: DEAD_ALL={len(killed_all)} {killed_all}")
    print(f"Across ALL 117 diagrams: ONLY_MU_1={len(killed_except_1)} {killed_except_1}")
    print(f"Across ALL 117 diagrams: FINITE_MU={len(finite_mu)} {[x[0] for x in finite_mu]}")
    print(f"\nAmong D_40, STILL OK by this 1-line linear sieve: {len(surv_40)}")
    for did, oks in surv_40:
        print(f"  No.{did:3d}: ok_mu_pos={oks}")

if __name__ == "__main__":
    main()
