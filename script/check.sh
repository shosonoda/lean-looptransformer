#!/usr/bin/env bash
# Compile one Lean file with the options of `lake build`, without building anything else.
#
# Usage: ./script/check.sh LoopTransformer/Some/File.lean
#
# During parallel work every agent checks only its own file with this script and never
# runs `lake build` (the build directory is shared: a build would replace the .olean files
# that the other agents' checks read). Imports are read from the .olean files as they were
# at the last coordinated build.
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR/.."
exec lake env lean -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
  -Dweak.linter.mathlibStandardSet=true -Dweak.linter.style.header=false "$@"
