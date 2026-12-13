#!/usr/bin/env bash
# Run with Zig 0.14.1, CMake, Ninja and gcc in PATH. Never refresh pins implicitly.
set -eu
src=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
cd "$work"
git init -q oqs
git -C oqs fetch -q --depth 1 https://github.com/open-quantum-safe/liboqs.git b1cbbb105ca2e1822ccbf8e981cd7a966ec23244
git -C oqs checkout -q --detach FETCH_HEAD
cat >compile <<'END'
set -e
cmake -S oqs -B "$1" -G Ninja -DCMAKE_BUILD_TYPE=Release -DOQS_ENABLE_KEM_CLASSIC_MCELIECE=ON -DOQS_DIST_BUILD=OFF -DOQS_OPT_TARGET=generic -DOQS_BUILD_ONLY_LIB=ON -DOQS_USE_OPENSSL=OFF -DOQS_MINIMAL_BUILD='KEM_classic_mceliece_8192128f;KEM_frodokem_1344_shake;KEM_hqc_5;KEM_ml_kem_1024;SIG_slh_dsa_pure_shake_256f;SIG_slh_dsa_pure_sha2_256f;SIG_ml_dsa_87' "${@:2}"
cmake --build "$1" -j4
END
cat >war <<'END'
#!/bin/sh
exec zig ar "$@"
END
cat >wranlib <<'END'
#!/bin/sh
exec zig ranlib "$@"
END
cat >wcc <<'END'
#!/bin/sh
exec zig cc -target wasm32-wasi -D_WASI_EMULATED_PROCESS_CLOCKS -D_WASI_EMULATED_SIGNAL "$@"
END
chmod +x war wranlib wcc
bash compile native
bash compile wasm2 -DOQS_EMBEDDED_BUILD=ON -DCMAKE_SYSTEM_NAME=Generic -DCMAKE_SYSTEM_PROCESSOR=wasm32 -DOQS_PERMIT_UNSUPPORTED_ARCHITECTURE=ON -DCMAKE_C_COMPILER=$PWD/wcc -DCMAKE_TRY_COMPILE_TARGET_TYPE=STATIC_LIBRARY -DCMAKE_AR=$PWD/war -DCMAKE_RANLIB=$PWD/wranlib
gcc -O3 -Inative/include "$src/core.c" native/lib/liboqs.a -lm -o kat
./wcc -s -O3 -mexec-model=reactor -Wl,-z,stack-size=4194304 -Wl,--initial-memory=25165824 -Wl,--max-memory=25165824 -Wl,--export=area -Wl,--export=setup -Wl,--export=run -Iwasm2/include "$src/core.c" wasm2/lib/liboqs.a -o core.wasm
./kat >kat.txt
cmp "$src/kat.txt" kat.txt
echo "196cdbbafa5f095c37af2b4b6cd3092f5e78507ee81a78c96cf4e81b18c11780  core.wasm" | sha256sum -c -
cp core.wasm "$src/"
