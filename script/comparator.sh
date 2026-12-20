#!/usr/bin/env bash
# Judge comparator/Solution.lean against comparator/Challenge.lean with `lake comparator`
# (part of Lean since v4.35.0; it replaces the standalone Comparator, lean4export and landrun).
#
# Usage:
#   ./script/comparator.sh [options] [-- <lake comparator args>...]
#
# Options:
#   --paranoid      Also run every external checker bundled with Lean (leanchecker-paranoid,
#                   lean4lean, nanoda, con-leche, con-ron) besides Lean's own kernel.
#   --no-sandbox    Run without the bubblewrap sandbox (the only way outside Linux; for your
#                   own code only, and a weaker certificate than a sandboxed run).
#   -h, --help      Show this help.
#
# `lake comparator` reads comparator.json and establishes that every theorem listed there
# is proved in Solution with exactly the statement of Challenge, uses only the permitted
# axioms and is accepted by the kernel. Exit codes: 0 accepted, 1 rejected, 2 could not start.

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=lib.sh
source "$SCRIPT_DIR/lib.sh"
cd "$ROOT_DIR"

PARANOID=0 NO_SANDBOX=0
while [ $# -gt 0 ]; do
  case "$1" in
    --paranoid)   PARANOID=1; shift ;;
    --no-sandbox) NO_SANDBOX=1; shift ;;
    -h|--help)    usage; exit 0 ;;
    --)           shift; break ;;
    *)            die "unknown option: $1 (see --help)" ;;
  esac
done

require_cmd lake "Install elan: https://github.com/leanprover/elan"
require_lean_minor 35
[ -f comparator.json ] || die "comparator.json not found"
[ -f lake-manifest.json ] || die "lake-manifest.json not found; run 'lake update' first"

select_sandbox "$NO_SANDBOX"
if [ "$SANDBOX" = unavailable ]; then
  warn "the sandbox is not available on this machine"
  sandbox_hint
  exit 2
fi

ARGS=()
[ "$PARANOID" = 1 ] && ARGS+=(--paranoid)
info "lake comparator (sandbox: $SANDBOX)"
exec lake comparator ${ARGS[@]+"${ARGS[@]}"} ${SANDBOX_ARGS[@]+"${SANDBOX_ARGS[@]}"} "$@"
