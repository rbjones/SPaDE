# Source this file: . ./spade_env.sh
# Works under bash and zsh. Do not execute it: it sets variables in this shell.
if [ -n "${ZSH_VERSION:-}" ]; then
  spade_self=${(%):-%x}
else
  spade_self=${BASH_SOURCE[0]:-$0}
fi
SPADEHOME=$(cd "$(dirname "$spade_self")" && pwd)
export SPADEHOME
unset spade_self

# Drop entries for any other SPaDE worktree, then prepend this one.
# Split with a loop instead of `read -ra`: zsh's read has no -a.
newpath=
rest=${PPDATABASEPATH-}
while [ -n "$rest" ]; do
  case $rest in
    *:*) p=${rest%%:*}; rest=${rest#*:} ;;
    *)   p=$rest; rest= ;;
  esac
  case $p in
    "$HOME"/git/SPaDE-* | "$SPADEHOME") ;;
    *) [ -z "$p" ] || newpath=${newpath:+$newpath:}$p ;;
  esac
done
export PPDATABASEPATH="$SPADEHOME${newpath:+:$newpath}"
