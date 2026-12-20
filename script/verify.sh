#!/usr/bin/env bash
# Official verification of a milestone: rebuild with Lean's kernel and replay the result
# through the checkers that ship with Lean (>= 4.35). Run it after working with
# ./script/fast.sh, before committing a milestone and before publishing.
#
# Usage:
#   ./script/verify.sh [options]
#
# Options:
#   --local           Only steps 1 and 2, which need no sandbox and run everywhere.
#   --paranoid        Steps 3 and 4 also run every external checker bundled with Lean
#                     (leanchecker-paranoid, lean4lean, nanoda, con-leche, con-ron).
#   --no-sandbox      Run steps 3 and 4 without the bubblewrap sandbox (the only way outside
#                     Linux; for your own code only, and a weaker certificate).
#   --no-comparator   Skip step 4 (e.g. while comparator/ is not written yet).
#   -h, --help        Show this help.
#
# Steps:
#   1. lake build        All default targets, elaborated with the kernel on, in .lake/build
#                        (never shared with the kernel-less builds of ./script/fast.sh).
#   2. leanchecker       Replay the library's modules through Lean's kernel in a fresh
#                        process, independently of the elaborator.
#   3. lake check        Export the library with everything it imports and replay it through
#                        the kernel; fails on `sorry` and on any non-standard axiom.
#                        With `import Mathlib` this replays all of Mathlib: a long run.
#   4. lake comparator   The theorems of comparator.json: same statement as the challenge,
#                        permitted axioms only, accepted by the kernel.
#
# Steps 3 and 4 run the judged code in a bubblewrap sandbox, which exists on Linux only.
# Only step 3 fails on `sorry`; steps 1 and 2 accept it, so the summary also reports how
# many declarations the build flagged with "declaration uses `sorry`".
# Exit codes: 0 every requested step passed; 1 a step failed; 2 steps 3 and 4 could not
# run (no sandbox). The output is copied to .lake/verify.log.

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=lib.sh
source "$SCRIPT_DIR/lib.sh"
cd "$ROOT_DIR"
C_INFO=""; C_WARN=""; C_ERR=""; C_OK=""; C_RESET=""   # the output goes to a log file as well

LOCAL=0 PARANOID=0 NO_SANDBOX=0 WITH_COMPARATOR=1
while [ $# -gt 0 ]; do
  case "$1" in
    --local)         LOCAL=1; shift ;;
    --paranoid)      PARANOID=1; shift ;;
    --no-sandbox)    NO_SANDBOX=1; shift ;;
    --no-comparator) WITH_COMPARATOR=0; shift ;;
    -h|--help)       usage; exit 0 ;;
    *)               die "unknown option: $1 (see --help)" ;;
  esac
done
[ "$LOCAL" = 1 ] && [ "$NO_SANDBOX" = 1 ] && die "--local and --no-sandbox exclude each other"

R_BUILD="not run" R_REPLAY="not run" R_CHECK="not run" R_COMPARATOR="not run" SORRIES="?"
BUILD_LOG=".lake/verify-build.log"

# lake build, keeping its output to count the `sorry` warnings (replayed from the build
# cache as well, so the count does not depend on what was rebuilt).
build_step() {
  lake build 2>&1 | tee "$BUILD_LOG"
  local status="${PIPESTATUS[0]}"
  SORRIES="$(grep -c 'declaration uses `sorry`' "$BUILD_LOG" || true)"
  return "$status"
}

# run_step <variable> <command...>: run the command and record ok / FAILED with its duration.
run_step() {
  local var="$1" t=$SECONDS; shift
  if "$@"; then eval "$var=\"ok (\$((SECONDS - t)) s)\""; return 0; fi
  eval "$var=\"FAILED (\$((SECONDS - t)) s)\""; return 1
}

summary() {
  local commit dirty=""
  if [ -n "${VERIFY_COMMIT:-}" ]; then
    # set where the sources are a copy without .git (e.g. a batch job on a cluster)
    commit="$VERIFY_COMMIT"
  else
    commit="$(git rev-parse --short HEAD 2>/dev/null || echo "no commit")"
    git diff --quiet HEAD 2>/dev/null || dirty=" + uncommitted changes"
  fi
  echo
  echo "==> Verification summary"
  echo "  date                $(date +%Y-%m-%d)"
  echo "  commit              $commit$dirty"
  echo "  toolchain           Lean $(lean_version)"
  echo "  sandbox             $SANDBOX"
  echo "  1. lake build       $R_BUILD; declarations using \`sorry\`: $SORRIES"
  echo "  2. leanchecker      $R_REPLAY"
  echo "  3. lake check       $R_CHECK"
  echo "  4. lake comparator  $R_COMPARATOR"
}

main() {
  require_cmd lake "Install elan: https://github.com/leanprover/elan"
  require_lean_minor 35
  local lib failed=0 extra=()
  lib="$(project_lib_name)"
  [ -n "$lib" ] || die "could not read the library name from lakefile.toml"
  [ "$PARANOID" = 1 ] && extra+=(--paranoid)
  if [ "$LOCAL" = 1 ]; then SANDBOX="not needed (--local)"; else SANDBOX="not reached"; fi

  info "1/4 lake build (Lean's kernel on)"
  if ! run_step R_BUILD build_step; then summary; return 1; fi

  info "2/4 leanchecker $lib (kernel replay of the library's modules)"
  run_step R_REPLAY lake env leanchecker "$lib" || failed=1

  if [ "$LOCAL" = 1 ]; then
    R_CHECK="skipped (--local)"; R_COMPARATOR="skipped (--local)"
  else
    select_sandbox "$NO_SANDBOX"
    if [ "$SANDBOX" = unavailable ]; then
      R_CHECK="NOT RUN (no sandbox on this machine)"; R_COMPARATOR="$R_CHECK"
      summary
      warn "steps 3 and 4 were not run: this is not a complete verification"
      sandbox_hint
      [ "$failed" = 0 ] && return 2
      return 1
    fi
    [ "$SANDBOX" = none ] && SANDBOX="none (--no-sandbox)"

    info "3/4 lake check (whole-library export, kernel replay, standard axioms only)"
    run_step R_CHECK lake check ${extra[@]+"${extra[@]}"} ${SANDBOX_ARGS[@]+"${SANDBOX_ARGS[@]}"} || failed=1

    if [ "$WITH_COMPARATOR" = 0 ]; then
      R_COMPARATOR="skipped (--no-comparator)"
    elif [ ! -f comparator.json ]; then
      R_COMPARATOR="skipped (no comparator.json)"
    else
      info "4/4 lake comparator (comparator.json)"
      run_step R_COMPARATOR lake comparator ${extra[@]+"${extra[@]}"} ${SANDBOX_ARGS[@]+"${SANDBOX_ARGS[@]}"} || failed=1
    fi
  fi

  summary
  if [ "$failed" != 0 ]; then
    echo "error: a step failed (see above)" >&2
  elif [ "$SORRIES" != 0 ]; then
    ok "Every requested step passed, but $SORRIES declaration(s) still use \`sorry\`: the library is not fully proved."
  else
    ok "Every requested step passed."
  fi
  return "$failed"
}

mkdir -p .lake
set +e
main 2>&1 | tee .lake/verify.log
exit "${PIPESTATUS[0]}"
