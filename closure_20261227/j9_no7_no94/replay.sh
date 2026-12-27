#!/usr/bin/env bash
# Run on the designated x86_64 Laptop WSL2. Nothing is installed outside this slot.
set -euo pipefail
usage(){
  cat <<'EOF'
bash replay.sh [smoke | product-smoke | product | fibres | audit | regenerate] [all | 7 | B4 | C2 | C4a | C4b]
smoke        Build and exercise the exact arithmetic kernels. No certificate files needed.
product-smoke   Build and test the independent 61-bit product verifier.
product      Recheck the complete integer norm identity without division. Accepts all
             or one of C2, C4a, C4b. Uses the signed coefficients from the package.
fibres       For one of C2, C4a, C4b only. Recheck source, small cases, the G2 and G3
             validation primes and the complete finite-algebra exclusion from the stored
             integer projections. Does not rebuild the integer CRT or include B4.
audit        Use the archived residues and integer values. Rebuild CRT, quotients, guards,
             two fresh modular projections, exceptional fibres and all-root checks.
regenerate   Also regenerate all input equations, prime residues and integer point values.
In audit and regenerate C2 includes B4. Each run uses a new subdirectory under the fixed slot and never writes
into the original certificate tree. Copy the complete package under the slot before use.
EOF
}
if [[ $# == 0 || "$1" == "-h" || "$1" == "--help" ]]; then usage; exit 0; fi
src=$(cd -- "$(dirname -- "$0")" && pwd -P)
root=$(cd -- "${REPLAY_ROOT:-$src}" && pwd -P)
venv=${VIRTUAL_ENV:?Activate the replay environment before running this script}/bin
[[ "$(uname -s)" == Linux && "$(uname -m)" == x86_64 && -x "$venv/python" ]]
[[ "$src" == "$root" || "$src" == "$root/"* ]]
if [[ "$1" != --limited ]]; then
  exec taskset -c 24-27 nice -n 19 bash "$src/replay.sh" --limited "$@"
fi
shift
mode=$1; which_case=${2:-all}
case "$mode" in smoke|product-smoke|product|fibres|audit|regenerate) ;; *) usage; exit 2;; esac
case "$which_case" in all|7|B4|C2|C4a|C4b) ;; *) usage; exit 2;; esac
if [[ "$mode" == product && ( "$which_case" == 7 || "$which_case" == B4 ) ]]; then usage; exit 2; fi
if [[ "$mode" == fibres && "$which_case" != C2 && "$which_case" != C4a && "$which_case" != C4b ]]; then usage; exit 2; fi
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1
export PYTHONNOUSERSITE=1 PYTHONDONTWRITEBYTECODE=1 PYTHONUNBUFFERED=1
unset PYTHONOPTIMIZE
export PATH="$venv:/usr/bin:/bin"
export TZ=Asia/Shanghai
function verify_limits(){
  local now
  now=$(date -Iseconds)
  echo "$now  nice=$(nice)  $(taskset -pc $$)"
  [[ $(nice) == 19 && "$(taskset -pc $$)" == *": 24-27" ]]
  awk '/^MemAvailable:/ {ok=($2>=12582912); print} END {exit !ok}' /proc/meminfo
  if [[ "$now" == 2026-12-27T* ]]; then
    export SPRINT_DEADLINE=1
    if [[ "$now" > 2026-12-27T07:29:59+08:00 ]]; then echo 'Sprint cutoff' >&2; exit 6; fi
  fi
}
verify_limits
cd "$src"
if [[ "$mode" != smoke && "$mode" != product-smoke ]]; then
  [[ -f SHA256SUMS && -d cert ]]
  sha256sum -c --quiet SHA256SUMS
  echo 'Package SHA-256 OK'
fi
work=$(mktemp -d "$root/replay.XXXXXXXX")
printf 'Replay output in %s\n' "$work"
cd "$work"
mkdir tmp lib usr-local
export TMPDIR="$work/tmp" XDG_CACHE_HOME="$work/tmp/cache"
export PYTHONPATH="${PYDEPS:-.}:$work/lib"
export LD_LIBRARY_PATH="$work/usr-local/usr/lib/x86_64-linux-gnu"
cp "$src"/*.py "$src"/*.c "$src"/cinterp.inc .
for deb in cpp-15-x86-64-linux-gnu libisl23 libmpc3 libflint22 libflint-dev; do
  dpkg-deb -x "$src/pkgs/$deb"_*.deb usr-local
done
python -m zipfile -e "$src/flint-wheel.whl" lib
if [[ "$mode" == product || "$mode" == product-smoke ]]; then
  verify_limits
  usr-local/usr/libexec/gcc/x86_64-linux-gnu/15/cc1 -I. -quiet -O3 -ftree-vectorize -march=znver4 -mtune=znver4 -mprefer-vector-width=512 -fPIC product_check.c -o product_check.s
  as --64 -o product_check.o product_check.s
  ld -z noexecstack -shared product_check.o -L/lib/x86_64-linux-gnu -l:libgcc_s.so.1 -o libproduct_check.so
  verify_limits
  python -u product_smoke.py
  if [[ "$mode" == product-smoke ]]; then echo 'PRODUCT SMOKE PASSED'; exit 0; fi
  for lab in C2 C4a C4b; do
    if [[ "$which_case" == all || "$which_case" == "$lab" ]]; then
      verify_limits
      python -u product_check.py "$src/cert" "$lab"
      cmp "product_${lab}.json" "$src/cert/product_review/product_${lab}.json"
      echo "Product witness matches $lab"
    fi
  done
  echo "REPLAY PASSED $mode $which_case"
  exit 0
fi
for pair in fastres:fastres cfast:cfast cgrid:grid csub:sub cref:cref; do
  srcfile=${pair%:*}; target=${pair#*:}
  verify_limits
  usr-local/usr/libexec/gcc/x86_64-linux-gnu/15/cc1 -I. -quiet -O3 -ftree-vectorize \
     -march=znver4 -mtune=znver4 -mprefer-vector-width=512 -fPIC "$srcfile.c" -o "$srcfile.s"
  as --64 -o "$srcfile.o" "$srcfile.s"
  ld -z noexecstack -shared "$srcfile.o" -L"$LD_LIBRARY_PATH" -lflint -o "lib$target.so"
done
function run_check(){
  verify_limits
  echo '+ python' "$@"
  python -u "$@"
}
run_check -c 'from crt_job import guard; import flint, sys, numpy, scipy; assert __debug__; print(guard(),sys.version,flint.__version__,flint.__file__,numpy.__version__,scipy.__version__)'
run_check ks.py
run_check kernel_tests.py
run_check algebra94.py
if [[ "$mode" == smoke ]]; then echo 'SMOKE PASSED'; exit 0; fi
function compare_artifact(){
  cmp -- "$1" "$src/cert/$1"
  printf 'Byte comparison OK %s\n' "$1"
}
function copy_input(){ cp -a --reflink=auto "$src/cert/$1" "$1"; }
function check_b4(){
  run_check -c 'from b_sym import bsave; bsave()'
  for n in 0 1 2 3; do compare_artifact b_e$n.txt; done
  run_check source_guard.py B4
  if [[ "$mode" == regenerate ]]; then
    run_check bcrt.py
  else
    for n in 1 2 3; do copy_input crtB$n; done
  fi
  run_check crt_audit.py B
  for n in 1 2 3; do
    compare_artifact crtB$n/bounded.bin
    compare_artifact crtB$n/hashes.txt
  done
  run_check b_fiber.py
  run_check b_extra.py
  run_check auxiliary.py B4
  run_check poly_checks.py B4
}
function check_seven(){
  copy_input n7_factors.json
  copy_input n7_coordinates.json
  run_check source_guard.py 7
  run_check n7_offline.py
  run_check n7sym.py
  for n in 0 1 2; do compare_artifact r7_$n.txt; done
  run_check n7_verify.py inputs fibres
  run_check witness7.py
  if [[ "$mode" == regenerate ]]; then run_check crt_job.py crt7 4; else copy_input crt7; fi
  run_check crt_audit.py 7
  run_check n7_verify.py projection
  run_check poly_checks.py 7
  for f in bounded.bin quotient.bin hashes.txt; do compare_artifact "crt7/$f"; done
}
function check_chart(){
  local lab=$1 p
  mkdir -p cdiag cgen
  copy_input "cdiag/${lab}_valuation.json"
  if [[ "$mode" == regenerate ]]; then
    (cd cgen; run_check ../c_system.py "$lab")
    if [[ "$lab" == C2 ]]; then run_check c_remove.py; fi
  else
    cp "$src"/cert/cgen/"$lab"_*.txt cgen/
  fi
  run_check source_guard.py "$lab"
  run_check c_bad.py "$lab"
  run_check c_mnorm.py "$lab"
  run_check norm_guard.py "$lab"
  for n in 0 3; do compare_artifact "cnorm/${lab}_$n.txt"; done
  run_check c_exception.py "$lab"
  if [[ "$mode" == regenerate ]]; then
    run_check ccrt.py 4 "$lab"
    run_check c_evalexact.py "$lab"
  else copy_input "crt$lab"; fi
  run_check c_reference.py 3 "$lab"
  for p in 2147352577 2145976321; do compare_artifact "crt$lab/extra/G3_$p.bin"; done
  if [[ "$mode" != fibres ]]; then
    run_check c_audit.py "$lab"
    run_check c_project.py certify "$lab"
  fi
  for f in hashes.txt bounded_0.bin bounded_1.bin bounded_2.bin common.bin remaining.bin quotient.bin \
           value_2.json value_-3.json value_5.json; do compare_artifact "crt$lab/$f"; done
  for p in 4293230593 2147352577 2145976321; do
    copy_input "cdiag/${lab}_${p}_2_e1.npy"
    copy_input "cdiag/${lab}_${p}_x1.npy"
  done
  run_check c_secondary.py all "$lab"
  for p in 4293230593 2147352577 2145976321; do compare_artifact "crt$lab/extra/G2_$p.bin"; done
  if [[ "$mode" != fibres ]]; then
    run_check c_project.py finish "$lab"
    run_check poly_checks.py "$lab"
  fi
  run_check all_roots.py verify "$lab"
  run_check bridge_check.py . "$lab"
}
if [[ "$mode" != fibres && ( "$which_case" == all || "$which_case" == B4 || "$which_case" == C2 ) ]]; then check_b4; fi
if [[ "$which_case" == all || "$which_case" == 7 ]]; then check_seven; fi
for lab in C2 C4a C4b; do
  if [[ "$which_case" == all || "$which_case" == "$lab" ]]; then check_chart "$lab"; fi
done
if [[ "$which_case" == all ]]; then
  verify_limits
  python -u c_regress.py >cregress.log
  run_check c_witness.py
  run_check sample_audit.py
  run_check mass_screen.py
  compare_artifact mass_screen.json
  run_check auxiliary.py C
  run_check limits.py
  compare_artifact limits.json
  run_check coefficient_links.py .
  verify_limits
  python cert_index.py >ARTIFACTS.tsv
  compare_artifact ARTIFACTS.tsv
fi
echo "REPLAY PASSED $mode $which_case"
