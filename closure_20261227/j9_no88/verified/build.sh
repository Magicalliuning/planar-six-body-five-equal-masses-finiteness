#!/bin/bash
set -euo pipefail
if [[ -x toolchain/usr/bin/x86_64-linux-gnu-g++-15 ]]; then
    t=$PWD/toolchain
    export LD_LIBRARY_PATH="$t/usr/lib/x86_64-linux-gnu:${LD_LIBRARY_PATH-}"
    cxx=("$t/usr/bin/x86_64-linux-gnu-g++-15" --sysroot="$t" -B"$t/usr/lib/x86_64-linux-gnu/" -L"/usr/lib/x86_64-linux-gnu/" -L"/lib/x86_64-linux-gnu/" -Wl,-rpath-link,"$t/usr/lib/x86_64-linux-gnu")
else
    cxx=(g++)
fi
"${cxx[@]}" -O3 -std=c++17 -fno-math-errno "$@"
