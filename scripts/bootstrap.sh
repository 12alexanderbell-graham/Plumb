#!/usr/bin/env bash
# Build and SHA-256-pin all native Plumb verifier tools from source into .tools/
# Works on macOS (arm64/x86_64) and Linux (x86_64/arm64).
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
TOOLS="$ROOT/.tools"
BUILD_DIR="${PLUMB_BUILD_DIR:-/tmp/plumb_build_$$}"
mkdir -p "$TOOLS" "$BUILD_DIR"
trap 'rm -rf "$BUILD_DIR"' EXIT

sha256_file() {
  if command -v shasum >/dev/null 2>&1; then
    shasum -a 256 "$1" | awk '{print $1}'
  else
    sha256sum "$1" | awk '{print $1}'
  fi
}

codesign_if_macos() {
  if [[ "$(uname -s)" == "Darwin" ]] && command -v codesign >/dev/null 2>&1; then
    codesign -f -s - "$1" >/dev/null 2>&1 || true
  fi
}

echo "[1/4] Checking toolchain prerequisites..."
for bin in lean leanc cargo cc; do
  if ! command -v "$bin" >/dev/null 2>&1; then
    echo "ERROR: required tool '$bin' not found in PATH." >&2
    exit 1
  fi
done
SYSROOT="$(lean --print-prefix)"
echo "      Lean sysroot: $SYSROOT ($(lean --version | head -n1))"

echo "[2/4] Building & pinning Lean 4 native verifiers (PlumbKernelTcb, PlumbCstGate, PlumbInspect, PlumbTacticRepl)..."
build_lean_tool() {
  local src_dir="$1"
  local lean_file="$2"
  local out_name="$3"
  local c_file="$BUILD_DIR/${out_name}.c"
  (cd "$src_dir" && lean -R . -c "$c_file" "$lean_file")
  leanc -O2 "$c_file" -L "$SYSROOT/lib/lean" -lleanshared -Wl,-rpath,"$SYSROOT/lib/lean" -o "$TOOLS/$out_name"
  codesign_if_macos "$TOOLS/$out_name"
  sha256_file "$TOOLS/$out_name" > "$TOOLS/${out_name}.bin.sha256"
  sha256_file "$src_dir/$lean_file" > "$TOOLS/${out_name}.src.sha256"
  echo "      pinned $out_name (bin=$(head -c 16 "$TOOLS/${out_name}.bin.sha256")...)"
}

build_lean_tool "$ROOT/lean_v2" "PlumbKernelTcb.lean" "plumb_kernel_tcb"
build_lean_tool "$ROOT/lean_v2" "PlumbCstGate.lean" "plumb_cst_gate"
build_lean_tool "$ROOT/lean_v2" "PlumbInspect.lean" "plumb_inspect"
build_lean_tool "$ROOT/lean_v2" "PlumbTacticRepl.lean" "plumb_tactic_repl"
build_lean_tool "$ROOT/scripts/external" "ExternalKernelCheck.lean" "external_kernel_check"
build_lean_tool "$ROOT/scripts/external" "compare_decls.lean" "compare_decls"

echo "[3/4] Building & pinning C rlimit helper (plumb_rlimit_exec)..."
cc -O2 -Wall "$ROOT/scripts/sandbox/plumb_rlimit_exec.c" -o "$TOOLS/plumb_rlimit_exec"
codesign_if_macos "$TOOLS/plumb_rlimit_exec"
sha256_file "$TOOLS/plumb_rlimit_exec" > "$TOOLS/plumb_rlimit_exec.bin.sha256"
sha256_file "$ROOT/scripts/sandbox/plumb_rlimit_exec.c" > "$TOOLS/plumb_rlimit_exec.src.sha256"
echo "      pinned plumb_rlimit_exec (bin=$(head -c 16 "$TOOLS/plumb_rlimit_exec.bin.sha256")...)"

echo "[4/4] Building & pinning #![forbid(unsafe_code)] Rust binaries (lrat-check, drat-trim-bin)..."
(cd "$ROOT/rust_core" && cargo build --release)
for rbin in lrat-check drat-trim-bin; do
  cp "$ROOT/rust_core/target/release/$rbin" "$TOOLS/$rbin"
  codesign_if_macos "$TOOLS/$rbin"
  sha256_file "$TOOLS/$rbin" > "$TOOLS/${rbin}.bin.sha256"
  # Pin combined source hash of rust_core/src
  (cd "$ROOT/rust_core" && find Cargo.toml src -type f | sort | xargs cat | (command -v shasum >/dev/null 2>&1 && shasum -a 256 || sha256sum) | awk '{print $1}') > "$TOOLS/${rbin}.src.sha256"
  echo "      pinned $rbin (bin=$(head -c 16 "$TOOLS/${rbin}.bin.sha256")...)"
done

if [[ "$(uname -s)" == "Darwin" ]]; then
  LIB_EXT="dylib"
else
  LIB_EXT="so"
fi
if [[ -f "$ROOT/rust_core/target/release/libopenclose_rust_core.${LIB_EXT}" ]]; then
  cp "$ROOT/rust_core/target/release/libopenclose_rust_core.${LIB_EXT}" "$TOOLS/libopenclose_rust_core.${LIB_EXT}"
  codesign_if_macos "$TOOLS/libopenclose_rust_core.${LIB_EXT}"
  sha256_file "$TOOLS/libopenclose_rust_core.${LIB_EXT}" > "$TOOLS/libopenclose_rust_core.${LIB_EXT}.bin.sha256"
  echo "      pinned libopenclose_rust_core.${LIB_EXT}"
fi

echo ""
echo "3rd-kernel binaries (nanoda_bin + exportshard):"
echo "  Required for full 3-kernel Lean verification (fail-closed by default)."
echo "  See README.md ('3rd-Kernel Setup') for pinned upstream build instructions."
echo ""
echo "Bootstrap complete! Tools pinned in $TOOLS"
