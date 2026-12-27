#!/usr/bin/env bash
# Offline replay, for Laptop WSL2. One foreground test at a time.
set -euo pipefail
export TZ=Asia/Shanghai
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1 PYTHONNOUSERSITE=1
unset PYTHONOPTIMIZE || true
ROOT=$(cd "$(dirname "$0")" && pwd -P)
case "$(uname -r)" in *microsoft*WSL2*) ;; *) echo "Laptop WSL2 required" >&2; exit 78;; esac
case "$ROOT" in ../*) ;; *) echo "outside this slot" >&2; exit 78;; esac
cd "$ROOT"
if [[ "${1:-}" != '--limited' ]]; then
    # The cutoff applies to the original sprint. Do not start a replay after it on sprint day.
    cap=()
    if [[ "$(date +%F)" == '2026-12-27' ]]; then
        left=$(( $(date -d '2026-12-27 07:48:00' +%s) - $(date +%s) ))
        ((left>0)) || exit 77
        cap=(timeout -k 5 "$left")
    fi
    exec taskset -c 24-26 nice -n 19 "${cap[@]}" bash "$ROOT/REPLAY.sh" --limited "$@"
fi
shift
mode=${1:-compact}
case "$mode" in
    hash|compact|energy|b|residues|coll|local-coll|border|real-core|real-kite|real-coll|real-list|points|asy79|fourier|high-energy|energy-audit|tree42|kite|verify|regenerate|regenerate-b|regenerate-energy|regenerate-coll|regenerate-kite|rational|sturm|trap|regenerate-trap|repeated|tree) ;;
    *) echo 'usage: bash REPLAY.sh {hash|compact|energy|b|residues|coll|local-coll|border|real-core|real-kite|real-coll|real-list|points|asy79|fourier|high-energy|energy-audit|tree42|kite|verify|regenerate|regenerate-b|regenerate-energy|regenerate-coll|regenerate-kite|rational|sturm|trap|regenerate-trap|repeated|tree}' >&2;exit 64;;
esac
guard(){
    local memory now
    now=$(date -Iseconds)
    if [[ $now == 2026-12-27* && "$mode" != hash && "$now" > 2026-12-27T07:29:59+08:00 ]]; then
        echo "no new long jobs after 07:30 on sprint day" >&2;exit 77
    fi
    memory=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)
    printf '%s MemAvailable=%s KiB\n' "$now" "$memory"
    ((memory>=12582912)) || exit 75
    [[ "$(awk '/^Cpus_allowed_list:/{print $2}' /proc/$$/status)" == '24-26' ]]
    [[ "$(ps -p $$ -o ni= | tr -d ' ')" == '19' ]]
    [[ $OMP_NUM_THREADS$OPENBLAS_NUM_THREADS$MKL_NUM_THREADS$RAYON_NUM_THREADS == 1111 ]]
}
guard
if [[ -f SHA256SUMS ]]; then
    sha256sum --check --quiet SHA256SUMS
    echo "delivered manifest PASS"
elif [[ "$mode" == hash ]]; then
    echo 'SHA256SUMS missing' >&2; exit 66
fi
if [[ "$mode" == hash ]]; then
    export PYTHONPATH=${PYDEPS:-.}
    python3 -S -u cert/receipts.py
    exit 0
fi
work=$(mktemp -d "$ROOT/replay.$mode.XXXXXXXX")
printf 'fresh workspace %s\n' "$work"
cp -R cert "$work/"
cp build.sh bootstrap.py "$work/"
mkdir "$work/data" "$work/logs" "$work/tmp" "$work/tmp/cache" "$work/tmp/home" "$work/toolchain"
if [[ "$mode" != regenerate* ]];then
    cp --reflink=auto data/*.json data/*.tree data/gaps.hex "$work/data/"
fi
cd "$work"
export TMPDIR="$PWD/tmp" HOME="$PWD/tmp/home" XDG_CACHE_HOME="$PWD/tmp/cache"
export PYTHONPATH="${PYDEPS:-.}:$PWD/deps"
PY=python3
[[ -x $PY ]]
ln -s "$ROOT/stage" wheels
run(){
    local label=$1;shift;guard
    echo "> $label"
    if ! "$@" >"logs/$label" 2>&1;then
        tail -n 35 "logs/$label" >&2
        exit 1
    fi
    tail -n 2 "logs/$label"
}
py(){
    local name=$1;shift
    run "$name" "$PY" -u "cert/$name.py" "$@"
}
same(){
    local f
    for f in "$@";do cmp "data/$f" "$ROOT/data/$f";done
}
sturm(){
    py real_sturm data/real_sturm.json
    same real_sturm.json
}
# Independent comparison paths that can run without a compiler or an offline package cache.
asy79(){
    local f
    for f in asy79_direct asy79_degree asy79_polys;do
        run "$f" "$PY" -S -u "cert/$f.py" "data/$f.json"
        same "$f.json"
    done
}
highenergy(){
    run high_energy "$PY" -S -u cert/high_energy.py data/high_energy.json
    same high_energy.json
}
if [[ "$mode" == high-energy ]];then
    highenergy
    echo "$mode PASS in $work"
    exit 0
fi
fourier(){
    run square_fourier "$PY" -S -u cert/square_fourier.py data/square_fourier.json
    same square_fourier.json
}
if [[ "$mode" == fourier ]];then
    fourier
    echo "$mode PASS in $work"
    exit 0
fi
if [[ "$mode" == asy79 ]];then
    asy79
    echo "$mode PASS in $work"
    exit 0
fi
points(){
    run real_contract "$PY" -S -u cert/real_contract.py data/real_contract.json
    same real_contract.json
    run point_border "$PY" -S -u cert/point_border.py data/point_border.json --link
    same point_border.json
}
auditenergy(){
    run energy_audit "$PY" -S -u cert/energy_audit.py data/energy_audit.json
    same energy_audit.json
}
if [[ "$mode" == points || "$mode" == energy-audit ]];then
    if [[ "$mode" == points ]];then points;else auditenergy;fi
    echo "$mode PASS in $work"
    exit 0
fi
reallist(){
    run real_list "$PY" -S -u cert/real_list.py data/real_list.md
    same real_list.md
}
if [[ "$mode" == real-list ]];then
    reallist
    echo "$mode PASS in $work"
    exit 0
fi
if [[ "$mode" == tree42 ]];then
    run energy42.python "$PY" -S -u cert/energy_independent.py data/energy42.tree data/energy42_independent.json
    same energy42_independent.json
    echo "$mode PASS in $work"
    exit 0
fi
if [[ "$mode" == local-coll ]];then
    py coll_small data/coll_small.json
    same coll_small.json
    echo "$mode PASS in $work"
    exit 0
fi
if [[ "$mode" == tree || "$mode" == sturm ]];then
    if [[ "$mode" == sturm ]];then sturm;else
        py mini data/mini.json
        same mini.json
        for t in energy energyB;do
            run "$t.python" "$PY" -u cert/energy_independent.py "data/$t.tree" "data/${t}_independent.json"
            same "${t}_independent.json"
        done
    fi
    echo "$mode PASS in $work"
    exit 0
fi
run python_bootstrap "$PY" -u bootstrap.py
if [[ "$mode" != compact && "$mode" != rational && "$mode" != border ]]; then
    guard
    while read -r rel hash;do
        f="$ROOT/stage/dev/${rel##*/}"
        printf '%s  %s\n' "$hash" "$f" | sha256sum --quiet --check -
        dpkg-deb -x "$f" toolchain
    done < "$ROOT/stage/dev.lock"
    # Resolve libc-dev linker scripts inside the private sysroot.
    base=/usr/lib/x86_64-linux-gnu
    for lib in libc.so.6 libgcc_s.so.1 libgmp.so.10 libm.so.6 libmpfr.so.6 libmvec.so.1 libstdc++.so.6 ld-linux-x86-64.so.2;do
        test -f "$base/$lib"
        ln -s "$base/$lib" "toolchain$base/$lib"
    done
    mkdir -p toolchain/lib64
    ln -s /lib64/ld-linux-x86-64.so.2 toolchain/lib64/
    ln -s usr/lib toolchain/lib
    test -x toolchain/usr/bin/x86_64-linux-gnu-g++-15
    export LD_LIBRARY_PATH="$PWD/toolchain/usr/lib/x86_64-linux-gnu"
fi
small(){
    local f
    for f in chart orbit_map torque_exact projection_bound gap_identity lift79 physical real_asy square square_alt zero twist rectangle asum acyclic stress_local;do
        py "$f" "data/$f.json"
        same "$f.json"
    done
    py energy_residuals
    gap_recheck
}
gap_recheck(){
    if [[ "$mode" == regenerate* ]];then
        run gap_generate "$PY" -u cert/gaps.py generate
        same gaps.hex gaps.json
    fi
    py gaps
}
inv(){
    if [[ "$mode" == regenerate* ]];then
        for p in 1000000009 1000000033;do
            run reconstruct$p "$PY" -u cert/reconstruct.py "$p" 32
            same "inv$p.json"
        done
        py aux_inv 64
        same inv_aux.json
    fi
    py compact_inv data/inv_compact.json
    py real_inv data/inv_real.json
    py match_inv data/inv_match.json
    same inv_compact.json inv_real.json inv_match.json
    local f
    for f in first_mass mass_identity mass_bounds mass_degrees; do
        py "$f" "data/$f.json"
        same "$f.json"
    done
}
gridbuild(){
    if [[ ! -x ./grid ]];then run grid_build bash build.sh cert/grid.cpp -o grid -lflint -lgmp;fi
}
residues(){
    run asyres_build bash build.sh cert/asy_residues.cpp -o asy_residues
    run asyres_cpp ./asy_residues
    py asy_residues logs/asyres_cpp data/asy_residues.json
    same asy_residues.json
}
bcheck(){
    gridbuild
    for p in 1000000009 1000000033;do
        run project$p "$PY" -u cert/bproject.py "$p"
        run side$p "$PY" -u cert/bside.py "$p"
        run solve$p "$PY" -u cert/bsolve.py "$p" 0 1 2
        run check$p "$PY" -u cert/bcheck.py "$p"
        same "bs$p.json" "bside$p.json" "bs_fiber${p}_"{0..2}.json
    done
    inv
    residues
    for f in bcol bextend bpairs;do
        py "$f" "data/$f.json"
        same "$f.json"
    done
}
heldbuild(){
    if [[ ! -x ./hold ]];then run hold_build bash build.sh cert/hold.cpp -o hold -lflint -lgmp;fi
}
border(){
    py coll_small data/coll_small.json
    same coll_small.json
    py border data/border.json
    same border.json
}
collinear(){
    border
    if [[ "$mode" == regenerate* ]];then
        run collinear_build bash build.sh cert/coll_res.cpp -o coll_res
        py collinear 0 1 2 3 4 5
        same coll{0..5}.json
    fi
    heldbuild
    run held_coll "$PY" -u cert/held.py coll
    same held_coll.json
    run vc7 "$PY" -u cert/verify_coll.py 1000000007 data/coll_checks7.json
    run vc9 "$PY" -u cert/verify_coll.py 1000000009 data/coll_checks.json
    same coll_checks7.json coll_checks.json
}
kites(){
    if [[ "$mode" == regenerate* ]];then
        run kite_build bash build.sh cert/kite_res.cpp -o kite_res -lflint -lgmp
        py make_kite 1 2
        same kite{0..5}.json
    fi
    heldbuild
    run held_kite "$PY" -u cert/held.py kite
    same held_kite.json
    for p in 1000000009 1000000033;do
        run kite$p "$PY" -u cert/verify_kite.py "$p" 0 1 2 3 4 5
        same ku{0..5}_"$p".json
    done
    py boundary_kite 0 1 2 3 4 5
    same kb{0..5}.json
}
repeated(){
    gridbuild
    py repeated data/repeated.json
    same repeated.json
    py repeated_mass data/repeated_mass.json
    same repeated_mass.json
}
trapezoid(){
    if [[ "$mode" == regenerate* ]];then
        run trap_build bash build.sh cert/trap_res.cpp -o trap_res -lflint -lgmp
        py make_trap
        same trap.json
    fi
    gridbuild
    heldbuild
    py verify_trap data/trap_checks.json
    same trap_checks.json
}
rationalcheck(){
    py verify_inv data/inv_check.json
    same inv_check.json
}
narrowbuild(){
    if [[ ! -x ./narrow ]];then
        run narrow_build bash build.sh cert/narrow.cpp -o narrow -lflint -lgmp
    fi
}
realkite(){
    narrowbuild
    py kite_real data/kite_real.json
    same kite_real.json
}
realcoll(){
    narrowbuild
    py coll_real data/coll_real.json
    same coll_real.json
}
realcore(){
    run concave_build bash build.sh cert/concave.cpp -o concave
    run concave ./concave data/concave.tree
    same concave.tree
    run concave_check "$PY" -S -u cert/concave_check.py data/concave_check.json
    same concave_check.json
    py concave_example data/concave_example.json
    same concave_example.json
}
energy(){
    local title
    for title in energy energyB energy42;do
        case "$title" in
            energy) opts=();;
            energyB) opts=(-DEQUAL_CORE);;
            energy42) opts=(-DBITS=42);;
        esac
        run "$title.build" bash build.sh cert/energy.cpp "${opts[@]}" -o "$title"
        if [[ "$mode" == regenerate* ]];then
            strategy=0; if [[ "$title" == energy42 ]];then strategy=1;fi
            run "$title.gen" "./$title" generate "data/$title.tree" "$strategy"
        fi
        run "$title.check" "./$title" check "data/$title.tree"
        run "$title.cover" "$PY" -u cert/energy_cover.py "data/$title.tree" "./$title" "$title"
        same "$title.tree" "${title}_coverage.json"
        run "$title.independent" "$PY" -u cert/energy_independent.py "data/$title.tree" "data/${title}_independent.json"
        same "${title}_independent.json"
    done
    py mini data/mini.json
    same mini.json
}
case "$mode" in
    compact) small;inv;;
    energy|regenerate-energy)
        for f in chart torque_exact projection_bound gap_identity;do
            py "$f" "data/$f.json"
            same "$f.json"
        done
        py energy_residuals;gap_recheck;energy;;
    b|regenerate-b) small;bcheck;;
    residues) residues;;
    real-core) realcore;;
    real-kite) realkite;;
    real-coll) realcoll;;
    border) border;;
    coll|regenerate-coll) py orbit_map data/orbit_map.json; same orbit_map.json; collinear;;
    kite|regenerate-kite) kites;;
    trap|regenerate-trap) trapezoid;;
    repeated) repeated;;
    rational) rationalcheck;;
    verify|regenerate) small;bcheck;energy;collinear;kites;trapezoid;repeated;realcore;realkite;realcoll;reallist;points;asy79;fourier;highenergy;auditenergy;sturm;rationalcheck;;
esac
echo "$mode PASS in $work"
