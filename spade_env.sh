# Source this file: . ./spade_env.sh
# Works under bash and zsh. Do not execute it: it sets variables in this shell.
#
# Puts this checkout root first on PPDATABASEPATH, ahead of the shared
# ProofPower databases, so that `spade` resolves to this worktree's
# spade.polydb and its parent rbjhol.polydb is still found. The path is
# derived from PPDIR rather than inherited, so sourcing is idempotent and
# moving between worktrees leaves exactly one checkout on the path.
# Build sequence: docs/admin/ampd013.md
if [ -n "${ZSH_VERSION:-}" ]; then
  spade_self=${(%):-%x}
else
  spade_self=${BASH_SOURCE[0]:-$0}
fi
SPADEHOME=$(cd "$(dirname "$spade_self")" && pwd)
unset spade_self

if [ -z "${PPDIR:-}" ]; then
  echo "spade_env.sh: PPDIR is not set; set it to the ProofPower root (docs/admin/ampd013.md)" >&2
  return 1 2>/dev/null || exit 1
fi

export SPADEHOME
export PPDATABASEPATH="$SPADEHOME:$PPDIR/bld/db"
