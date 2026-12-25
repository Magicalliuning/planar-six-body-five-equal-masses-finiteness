#!/usr/bin/env python3
"""Extract all 117 exact zw-diagrams from Chang-Chen arXiv:2303.02853 PDFs."""
import json
import math
import pathlib
import re
import zlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "refs" / "2303.02853" / "figures"
OUT_JSON = ROOT / "data" / "diagrams_117.json"

FILES = [
    ("06-01.pdf", 1, 30),
    ("06-02.pdf", 31, 60),
    ("06-03.pdf", 61, 90),
    ("06-04.pdf", 91, 117),
]

def classify_rgb(r, g, b):
    if abs(r - 1.0) < 0.05 and abs(g - 0.3) < 0.05 and abs(b - 0.3) < 0.05:
        return "z"   # red
    if abs(r - 0.2) < 0.05 and abs(g - 0.7) < 0.05 and abs(b - 1.0) < 0.05:
        return "w"   # blue
    if abs(r - 0.5) < 0.05 and abs(g - 0.3) < 0.05 and abs(b - 0.9) < 0.05:
        return "zw"  # purple
    if abs(r - 1.0) < 0.05 and abs(g - 1.0) < 0.05 and abs(b - 1.0) < 0.05:
        return "0"   # white
    return None

def parse_pdf(path, start_id, end_id):
    data = path.read_bytes()
    streams = re.findall(rb"stream\r?\n(.*?)\r?\nendstream", data, re.S)
    text = None
    for s in streams:
        try:
            d = zlib.decompress(s).decode("latin1", errors="ignore")
            if "0.2 0.7 1 RG" in d or "1 0.3 0.3 RG" in d:
                text = d
                break
        except Exception:
            pass
    assert text is not None, f"No colored stream in {path}"

    # Each diagram sits inside a clip box "x1 y1 m x1 y2 l x2 y2 l x2 y1 l W* n"
    # of width ~240 and height ~216 (varies slightly).
    # Let's parse tokens line by line tracking current color and clip box.
    lines = text.splitlines()
    # Find all clip rectangles defining individual diagrams (exclude page clip > 400).
    # Better: collect all line segments (edges) and filled circles (vertices) with colors and coords,
    # then cluster by grid cells!
    cur_rgb = None
    cur_stroke = None
    edges = []   # (x1, y1, x2, y2, color)
    disks = []   # (cx, cy, color)
    # Track current path
    path_pts = []
    bezier_pts = []
    i = 0
    while i < len(lines):
        ln = lines[i].strip()
        m_rg = re.match(r"^([\d.]+)\s+([\d.]+)\s+([\d.]+)\s+RG$", ln)
        if m_rg:
            cur_stroke = tuple(float(x) for x in m_rg.groups())
            i += 1
            continue
        m_rgb = re.match(r"^([\d.]+)\s+([\d.]+)\s+([\d.]+)\s+rg$", ln)
        if m_rgb:
            cur_rgb = tuple(float(x) for x in m_rgb.groups())
            i += 1
            continue
        m_g = re.match(r"^([\d.]+)\s+g$", ln)
        if m_g:
            gv = float(m_g.group(1))
            cur_rgb = (gv, gv, gv)
            i += 1
            continue
        m_m = re.match(r"^([-\d.]+)\s+([-\d.]+)\s+m$", ln)
        if m_m:
            path_pts = [(float(m_m.group(1)), float(m_m.group(2)))]
            bezier_pts = []
            i += 1
            continue
        m_l = re.match(r"^([-\d.]+)\s+([-\d.]+)\s+l$", ln)
        if m_l:
            path_pts.append((float(m_l.group(1)), float(m_l.group(2))))
            i += 1
            continue
        m_c = re.match(r"^([-\d.]+)\s+([-\d.]+)\s+([-\d.]+)\s+([-\d.]+)\s+([-\d.]+)\s+([-\d.]+)\s+c$", ln)
        if m_c:
            vals = [float(x) for x in m_c.groups()]
            bezier_pts.append((vals[4], vals[5]))
            i += 1
            continue
        if ln == "S":
            if len(path_pts) == 2 and not bezier_pts and cur_stroke is not None:
                c = classify_rgb(*cur_stroke)
                if c in ("z", "w", "zw"):
                    (x1, y1), (x2, y2) = path_pts
                    dist = math.hypot(x2 - x1, y2 - y1)
                    if 40 < dist < 220:
                        edges.append((x1, y1, x2, y2, c))
            path_pts = []
            bezier_pts = []
            i += 1
            continue
        if ln in ("f", "f*"):
            if len(bezier_pts) >= 4 and len(path_pts) == 1 and cur_rgb is not None:
                c = classify_rgb(*cur_rgb)
                if c in ("z", "w", "zw", "0"):
                    allp = path_pts + bezier_pts
                    xs = [p[0] for p in allp]
                    ys = [p[1] for p in allp]
                    w = max(xs) - min(xs)
                    h = max(ys) - min(ys)
                    if 25 < w < 50 and 25 < h < 50:
                        cx = 0.5 * (min(xs) + max(xs))
                        cy = 0.5 * (min(ys) + max(ys))
                        disks.append((cx, cy, c))
            path_pts = []
            bezier_pts = []
            i += 1
            continue
        if ln in ("n", "B", "b", "s"):
            path_pts = []
            bezier_pts = []
        i += 1

    # Group disks into clusters of 6 vertices (each diagram is in a grid cell ~240x240)
    # Assign each disk to (row, col) using grid spacing.
    assert len(disks) == 6 * (end_id - start_id + 1), f"{path.name}: got {len(disks)} disks, expected {6*(end_id-start_id+1)}"
    # Cluster by connected proximity or fixed 5-column layout!
    # Notice diagrams are arranged in rows of 5! Sort disks by cy, bucket into rows (gap > 80).
    disks_sorted = sorted(disks, key=lambda d: d[1])
    rows = []
    for d in disks_sorted:
        if not rows or d[1] - rows[-1][-1][1] > 10:
            rows.append([d])
        else:
            rows[-1].append(d)
    # Wait: within one diagram row, y takes 3 distinct values (top pair 2,3; mid pair 1,4; bot pair 5,6)!
    # So split rows whenever gap > 100? Actually compute centroids of 6-tuples directly!
    # Better: group disks using union-find where distance < 175 (within a diagram max vertex dist ~155; across diagrams > 100? Let's check!)
    n_d = len(disks)
    # Actually find diagram row bands by y gap > 100? Let's inspect x/y ranges!
    xs = sorted(d[0] for d in disks)
    ys = sorted(d[1] for d in disks)
    # Use clip boxes directly! Re-parse clip boxes!
    clips = []
    pat = re.compile(
        r"([-\d.]+)\s+([-\d.]+)\s+m\s+"
        r"([-\d.]+)\s+([-\d.]+)\s+l\s+"
        r"([-\d.]+)\s+([-\d.]+)\s+l\s+"
        r"([-\d.]+)\s+([-\d.]+)\s+l\s+W\*\s+n"
    )
    for m in pat.finditer(text):
        vals = [float(x) for x in m.groups()]
        cx = vals[0::2]
        cy = vals[1::2]
        x0, x1, y0, y1 = min(cx), max(cx), min(cy), max(cy)
        if 180 < (x1 - x0) < 300 and 180 < (y1 - y0) < 300:
            clips.append((x0, y0, x1, y1))
    # Deduplicate clips
    uniq_clips = []
    for cl in clips:
        if not any(all(abs(a - b) < 2 for a, b in zip(cl, u)) for u in uniq_clips):
            uniq_clips.append(cl)
    assert len(uniq_clips) == (end_id - start_id + 1), f"{path.name}: {len(uniq_clips)} clips"
    # Sort clips top-to-bottom (row), left-to-right (col)
    # Group y0 into rows (diff < 20)
    uniq_clips.sort(key=lambda c: (round(c[1] / 100.0), c[0]))
    # More robust row sort:
    row_groups = []
    for cl in sorted(uniq_clips, key=lambda c: c[1]):
        if not row_groups or cl[1] - row_groups[-1][0][1] > 100:
            row_groups.append([cl])
        else:
            row_groups[-1].append(cl)
    ordered_clips = []
    for rg in row_groups:
        ordered_clips.extend(sorted(rg, key=lambda c: c[0]))

    diagrams = {}
    for offset, (x0, y0, x1, y1) in enumerate(ordered_clips):
        did = start_id + offset
        my_disks = [d for d in disks if x0 <= d[0] <= x1 and y0 <= d[1] <= y1]
        my_edges = [e for e in edges if x0 <= e[0] <= x1 and y0 <= e[1] <= y1 and x0 <= e[2] <= x1 and y0 <= e[3] <= y1]
        assert len(my_disks) == 6, f"diag {did}: {len(my_disks)} disks"
        # Identify vertex label 1..6 by angle around centroid!
        # In Mathematica code: k -> {Cos[2(k-1)pi/6], Sin[2(k-1)pi/6]} with y flipped in PDF!
        # In PDF: 1 is rightmost (angle 0), 2 is top-right (angle -pi/3 since PDF y goes down),
        # 3 is top-left (-2pi/3), 4 is leftmost (pi), 5 is bottom-left (+2pi/3), 6 is bottom-right (+pi/3).
        cx = sum(d[0] for d in my_disks) / 6.0
        cy = sum(d[1] for d in my_disks) / 6.0
        # Compute standard angle with y pointing UP (i.e. -(d[1]-cy))
        labeled = []
        for dx, dy, col in my_disks:
            ang = math.atan2(-(dy - cy), dx - cx)
            if ang < -0.2:
                ang += 2 * math.pi
            # Expected: 1->0, 2->pi/3, 3->2pi/3, 4->pi, 5->4pi/3, 6->5pi/3
            lbl = int(round(ang / (math.pi / 3.0))) % 6 + 1
            labeled.append((lbl, dx, dy, col))
        labels_set = sorted(l[0] for l in labeled)
        assert labels_set == [1, 2, 3, 4, 5, 6], f"diag {did}: bad labels {labels_set}"
        vpos = {l: (x, y) for l, x, y, _ in labeled}
        vcol = {l: c for l, _, _, c in labeled}

        def nearest_v(x, y):
            best = min(range(1, 7), key=lambda k: math.hypot(x - vpos[k][0], y - vpos[k][1]))
            dist = math.hypot(x - vpos[best][0], y - vpos[best][1])
            assert dist < 25, f"diag {did}: endpoint ({x},{y}) far from vertex {best}: {dist:.1f}"
            return best

        Z = [[0] * 6 for _ in range(6)]
        W = [[0] * 6 for _ in range(6)]
        for k in range(1, 7):
            c = vcol[k]
            if c in ("z", "zw"):
                Z[k - 1][k - 1] = 1
            if c in ("w", "zw"):
                W[k - 1][k - 1] = 1
        for ex1, ey1, ex2, ey2, ec in my_edges:
            u = nearest_v(ex1, ey1)
            v = nearest_v(ex2, ey2)
            assert u != v, f"diag {did}: self edge {u}"
            if ec in ("z", "zw"):
                Z[u - 1][v - 1] = Z[v - 1][u - 1] = 1
            if ec in ("w", "zw"):
                W[u - 1][v - 1] = W[v - 1][u - 1] = 1
        diagrams[str(did)] = {"Z": Z, "W": W}
    return diagrams

def verify_rules(diagrams):
    issues = []
    for did_s, d in sorted(diagrams.items(), key=lambda kv: int(kv[0])):
        did = int(did_s)
        Z, W = d["Z"], d["W"]
        # Rule 1a (one color): at least 1 stroke; every circle has a stroke.
        z_edges = [(i, j) for i in range(6) for j in range(i + 1, 6) if Z[i][j]]
        w_edges = [(i, j) for i in range(6) for j in range(i + 1, 6) if W[i][j]]
        if not z_edges or not w_edges:
            issues.append((did, "Rule 1a: empty color"))
        for i in range(6):
            zdeg = sum(Z[i][j] for j in range(6) if j != i)
            wdeg = sum(W[i][j] for j in range(6) if j != i)
            if Z[i][i] and zdeg == 0:
                issues.append((did, f"Rule 1a: z-circle {i+1} isolated"))
            if W[i][i] and wdeg == 0:
                issues.append((did, f"Rule 1a: w-circle {i+1} isolated"))
            if zdeg == 1 and not Z[i][i]:
                issues.append((did, f"Rule 1a: z-leaf {i+1} uncircled"))
            if wdeg == 1 and not W[i][i]:
                issues.append((did, f"Rule 1a: w-leaf {i+1} uncircled"))
        # Circling method
        for i, j in z_edges:
            if W[i][i] != W[j][j]:
                issues.append((did, f"Circling: z-edge {i+1}-{j+1} mismatch w-circle"))
        for i, j in w_edges:
            if Z[i][i] != Z[j][j]:
                issues.append((did, f"Circling: w-edge {i+1}-{j+1} mismatch z-circle"))
        # Rule 2a: each zw-edge end has another z-stroke and w-stroke
        zw_edges = [(i, j) for i in range(6) for j in range(i + 1, 6) if Z[i][j] and W[i][j]]
        if len(zw_edges) == 1:
            issues.append((did, "Cor 2h: single zw-edge"))
        for i, j in zw_edges:
            for u in (i, j):
                zdeg = sum(Z[u][v] for v in range(6) if v != u)
                wdeg = sum(W[u][v] for v in range(6) if v != u)
                if zdeg < 2 or wdeg < 2:
                    issues.append((did, f"Rule 2a: zw-edge {i+1}-{j+1} at {u+1} zdeg={zdeg} wdeg={wdeg}"))
        # Cor 2e: any triple has 0,1,2,3,6 strokes
        for i in range(6):
            for j in range(i + 1, 6):
                for k in range(j + 1, 6):
                    s = Z[i][j] + Z[i][k] + Z[j][k] + W[i][j] + W[i][k] + W[j][k]
                    if s not in (0, 1, 2, 3, 6):
                        # Wait: Rule 2e says if 3 edges form a triangle they have the same type (so 3 or 6 strokes);
                        # if <=2 edges they have at most 4 strokes (Wait: 2 zw-edges -> Rule 2b forces 3rd zw-edge, so 6 strokes!
                        # 1 zw + 1 z -> 3 strokes! 1 z + 1 w -> 2 strokes!)
                        issues.append((did, f"Cor 2e: triple {(i+1,j+1,k+1)} has {s} strokes"))
                    # Also check 3 edges same type
                    ez = int(bool(Z[i][j] or W[i][j]))
                    ek = int(bool(Z[i][k] or W[i][k]))
                    ej = int(bool(Z[j][k] or W[j][k]))
                    if ez and ek and ej:
                        t = {(Z[i][j], W[i][j]), (Z[i][k], W[i][k]), (Z[j][k], W[j][k])}
                        if len(t) != 1:
                            issues.append((did, f"Rule 2e: triangle {(i+1,j+1,k+1)} mixed types {t}"))
    return issues

def main():
    all_diags = {}
    for fname, s, e in FILES:
        ds = parse_pdf(FIG_DIR / fname, s, e)
        all_diags.update(ds)
        print(f"Parsed {fname}: {len(ds)} diagrams ({s}..{e})")
    assert len(all_diags) == 117
    issues = verify_rules(all_diags)
    print(f"Rule violations across all 117 diagrams: {len(issues)}")
    for it in issues[:30]:
        print(" ", it)
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(all_diags, indent=1, sort_keys=True))
    print(f"Saved {OUT_JSON}")

    # Spot-check diagrams 101, 102, 104, 107, 111, 116, 117, 63, 66, 88, 93, 94, 98, 8
    for did in [8, 46, 47, 62, 63, 66, 88, 93, 94, 98, 101, 102, 104, 107, 111, 116, 117]:
        d = all_diags[str(did)]
        Z, W = d["Z"], d["W"]
        zc = [i + 1 for i in range(6) if Z[i][i]]
        wc = [i + 1 for i in range(6) if W[i][i]]
        ze = [(i + 1, j + 1) for i in range(6) for j in range(i + 1, 6) if Z[i][j] and not W[i][j]]
        we = [(i + 1, j + 1) for i in range(6) for j in range(i + 1, 6) if W[i][j] and not Z[i][j]]
        zwe = [(i + 1, j + 1) for i in range(6) for j in range(i + 1, 6) if Z[i][j] and W[i][j]]
        print(f"No.{did:3d}: zc={zc} wc={wc} | z={ze} w={we} zw={zwe}")

if __name__ == "__main__":
    main()
