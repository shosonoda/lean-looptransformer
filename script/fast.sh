#!/usr/bin/env bash
# Fast development loop: build with Lean's kernel switched off and let nano-lean
# (https://github.com/sdiehl/nano-lean, a parallel, cached type checker) check the
# result instead. NOT a verification: finish every milestone with ./script/verify.sh.
#
# Usage:
#   ./script/fast.sh <command> [args...]
#
# Commands:
#   setup              Install nano-lean (nl-fast, nl-watch) with cargo.
#   build [targets]    lake build without the kernel (default: the library).
#   lean <file>        Elaborate one file without the kernel; its imports are built first.
#   check [modules]    build, then check every declaration with nano-lean
#                      (default: the library and everything it imports).
#   watch [modules]    Rebuild and recheck on every save (nl-watch); Ctrl-C to stop.
#   lake <args>...     Run any lake command with the fast configuration.
#   clean              Remove the fast build directory and the nano-lean cache.
#   -h, --help         Show this help.
#
# Environment:
#   NANO_LEAN_JOBS     Checker threads (default: all cores).
#   NANO_LEAN_REV      nano-lean tag installed by `setup` (default: v0.4.4).
#   NANO_LEAN_RUST     Rust toolchain used by `setup` when the default rustc is older
#                      than 1.95 (default: 1.97.1, installed with rustup).
#
# How it works: .lake/lakefile.fast.toml is regenerated from lakefile.toml on every run.
# It is the same package with `debug.skipKernelTC = true` and its own build directory
# .lake/build-fast, so the official build in .lake/build (used by `lake build`, the
# editor, the blueprint and ./script/verify.sh) never contains unchecked declarations.
# nano-lean records the declarations it accepted in .lake/nano-lean.accepted and skips
# them on the next run; the first `check` goes through all of Mathlib (about a minute).

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=lib.sh
source "$SCRIPT_DIR/lib.sh"
cd "$ROOT_DIR"

FAST_CONFIG=".lake/lakefile.fast.toml"
FAST_BUILD_DIR=".lake/build-fast"
FAST_BIN=".lake/fast-bin"
NANO_CACHE=".lake/nano-lean.accepted"
NANO_LEAN_REPO="https://github.com/sdiehl/nano-lean"
NANO_LEAN_REV="${NANO_LEAN_REV:-v0.4.4}"
NANO_LEAN_RUST="${NANO_LEAN_RUST:-1.97.1}"
NANO_LEAN_MIN_RUSTC=95   # nano-lean's dependencies need rustc >= 1.95
JOBS="${NANO_LEAN_JOBS:-$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 4)}"

# ---------------------------------------------------------------------------
# fast configuration
# ---------------------------------------------------------------------------

# Regenerate $FAST_CONFIG from lakefile.toml: add the build directory to the top-level
# keys (they must precede the first table) and the option to [leanOptions].
write_fast_config() {
  [ -f lakefile.toml ] || die "lakefile.toml not found (a lakefile.lean is not supported by this script)"
  mkdir -p .lake
  awk -v dir="$FAST_BUILD_DIR" '
    BEGIN { top = 0; opts = 0 }
    !top && /^buildDir[ \t]*=/ { next }
    !top && /^\[/ { print "buildDir = \"" dir "\""; print ""; top = 1 }
    { print }
    /^\[leanOptions\][ \t]*(#.*)?$/ { print "debug.skipKernelTC = true"; opts = 1 }
    END {
      if (!top) print "buildDir = \"" dir "\""
      if (!opts) { print ""; print "[leanOptions]"; print "debug.skipKernelTC = true" }
    }' lakefile.toml > "$FAST_CONFIG.tmp"
  if cmp -s "$FAST_CONFIG.tmp" "$FAST_CONFIG" 2>/dev/null; then
    rm -f "$FAST_CONFIG.tmp"
  else
    mv -f "$FAST_CONFIG.tmp" "$FAST_CONFIG"
  fi
}

fast_lake() { lake -f "$FAST_CONFIG" "$@"; }

need_lake() {
  require_cmd lake "Install elan: https://github.com/leanprover/elan"
  write_fast_config
}

need_nano() {
  require_cmd "$1" "Install nano-lean with: ./script/fast.sh setup"
}

default_modules() {
  local lib; lib="$(project_lib_name)"
  [ -n "$lib" ] || die "could not read the library name from lakefile.toml"
  echo "$lib"
}

# ---------------------------------------------------------------------------
# commands
# ---------------------------------------------------------------------------

cmd_setup() {
  require_cmd cargo "Install Rust with rustup: https://rustup.rs/"
  local minor cargo_tc=""
  minor="$(rustc --version 2>/dev/null | sed -E -n 's/^rustc 1\.([0-9]+)\..*/\1/p' || true)"
  if [ -z "$minor" ] || [ "$minor" -lt "$NANO_LEAN_MIN_RUSTC" ]; then
    require_cmd rustup "nano-lean needs rustc >= 1.$NANO_LEAN_MIN_RUSTC; install rustup (https://rustup.rs/) or a newer Rust"
    info "rustc is older than 1.$NANO_LEAN_MIN_RUSTC; installing the Rust toolchain $NANO_LEAN_RUST with rustup"
    rustup toolchain install "$NANO_LEAN_RUST" --profile minimal
    cargo_tc="+$NANO_LEAN_RUST"
  fi
  info "Installing nano-lean $NANO_LEAN_REV with cargo (a few minutes the first time)"
  # shellcheck disable=SC2086
  cargo $cargo_tc install --locked --git "$NANO_LEAN_REPO" --tag "$NANO_LEAN_REV"
  command -v nl-fast >/dev/null 2>&1 \
    || warn "nl-fast is installed but not in PATH; add the cargo bin directory (~/.cargo/bin) to PATH"
  ok "nano-lean $NANO_LEAN_REV is installed (nl-fast, nl-watch)"
}

cmd_build() {
  need_lake
  [ $# -gt 0 ] || set -- "$(default_modules)"
  info "Building $* without the kernel ($FAST_BUILD_DIR)"
  fast_lake build "$@"
}

cmd_lean() {
  [ $# -ge 1 ] || die "usage: ./script/fast.sh lean <file> [-- <lean args>...]"
  need_lake
  fast_lake lean "$@"
}

cmd_check() {
  need_nano nl-fast
  [ $# -gt 0 ] || set -- "$(default_modules)"
  cmd_build "$@"
  local roots; roots="$(IFS=,; echo "$*")"
  info "Checking $* and their imports with nano-lean ($JOBS threads)"
  if fast_lake env nl-fast --olean "$roots" -j "$JOBS" --quiet --cache "$NANO_CACHE"; then
    ok "nano-lean accepts $* (not a verification; run ./script/verify.sh at the next milestone)"
  else
    die "nano-lean rejected a declaration (see above)"
  fi
}

cmd_watch() {
  need_nano nl-watch
  need_lake
  [ $# -gt 0 ] || set -- "$(default_modules)"
  # nl-watch calls `lake build` and `lake env` itself; this shim makes those calls use
  # the fast configuration.
  local real_lake; real_lake="$(command -v lake)"
  case "$real_lake" in "$ROOT_DIR/$FAST_BIN"/*) die "PATH already contains $FAST_BIN; start from a clean shell" ;; esac
  mkdir -p "$FAST_BIN"
  printf '#!/bin/sh\nexec "%s" -f "%s" "$@"\n' "$real_lake" "$FAST_CONFIG" > "$FAST_BIN/lake"
  chmod +x "$FAST_BIN/lake"
  info "Watching $* (kernel off, nano-lean with $JOBS threads); Ctrl-C to stop"
  PATH="$ROOT_DIR/$FAST_BIN:$PATH" exec nl-watch "$@" -j "$JOBS"
}

cmd_lake() {
  need_lake
  fast_lake "$@"
}

cmd_clean() {
  info "Removing $FAST_BUILD_DIR, $FAST_CONFIG, $FAST_BIN and $NANO_CACHE"
  rm -rf "$FAST_BUILD_DIR" "$FAST_CONFIG" "$FAST_CONFIG.tmp" "$FAST_BIN" "$NANO_CACHE"
}

[ $# -gt 0 ] || { usage >&2; exit 2; }
cmd="$1"; shift
case "$cmd" in
  setup)     cmd_setup "$@" ;;
  build)     cmd_build "$@" ;;
  lean)      cmd_lean "$@" ;;
  check)     cmd_check "$@" ;;
  watch)     cmd_watch "$@" ;;
  lake)      cmd_lake "$@" ;;
  clean)     cmd_clean "$@" ;;
  -h|--help) usage ;;
  *)         die "unknown command: $cmd (see --help)" ;;
esac
