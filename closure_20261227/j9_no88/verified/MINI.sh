#!/usr/bin/env bash
# Independent standard-library replay. Run with bash inside the assigned Laptop WSL2 slot.
set -euo pipefail
export TZ=Asia/Shanghai OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1 PYTHONNOUSERSITE=1 PYTHONPATH=${PYDEPS:-.}
unset PYTHONOPTIMIZE || true
cd "$(dirname "$0")"
D=$(pwd -P)
case "$(uname -r)" in *microsoft*WSL2*) ;; *) exit 78 ;;esac
case "$D" in ../*) ;; *) exit 78 ;;esac
if [[ ${1:-} != --limited ]]; then
    cap=()
    if [[ "$(date +%F)" == 2026-12-27 ]];then
        left=$(( $(date -d '2026-12-27 07:48:00' +%s)-$(date +%s) ))
        ((left>0)) || exit 77
        cap=(timeout -k 5 "$left")
    fi
    exec taskset -c 24-26 nice -n 19 "${cap[@]}" bash "$D/MINI.sh" --limited
fi
guard(){
    local m now
    now=$(date -Iseconds)
    m=$(awk '/MemAvailable:/{print $2}' /proc/meminfo)
    echo "$now MemAvailable=$m KiB"
    ((m>=12582912))
    if [[ $now == 2026-12-27* && "$now" > 2026-12-27T07:29:59+08:00 ]];then exit 77;fi
    [[ "$(awk '/^Cpus_allowed_list:/{print $2}' /proc/$$/status)" == 24-26 ]]
    [[ "$(ps -p $$ -o ni= | tr -d ' ')" == 19 ]]
}
guard
sha256sum --check --quiet SHA256SUMS
echo 'manifest PASS'
T=$(mktemp -d "$D/check.XXXXXXXX")
echo "Temporary output $T"
export TMPDIR="$T" HOME="$T" XDG_CACHE_HOME="$T"
PY=python3
"$PY" -S -u cert/mini.py "$T/mini.json"
cmp "$T/mini.json" data/mini.json
for t in energy energyB;do
    guard
    "$PY" -S -u cert/energy_independent.py "data/$t.tree" "$T/${t}_independent.json"
    cmp "$T/${t}_independent.json" "data/${t}_independent.json"
done
echo 'MINI PASS, both interval proofs recomputed'
