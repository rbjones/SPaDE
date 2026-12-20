# ProofPower databases: build sequence and environment

## Introduction

SPaDE work runs on a hierarchy of ProofPower databases. Each is built on the one above it, and each level has a different lifetime: the lower levels are built once and treated as stable, the top level is rebuilt per checkout and changes constantly. This document records that sequence, where each database lives, and what the environment has to provide for it to resolve.

It is the procedure behind [ampd004.md](ampd004.md#opening-a-task), which states the per-worktree database rule without the build mechanics, and behind the container workflows, which follow the same sequence in a different setting.

## The hierarchy

| Database | Built on | Contains | Lives in |
|---|---|---|---|
| `hol.polydb` | the ProofPower build | HOL | `$PPDIR/bld/db` |
| `maths_egs.polydb` | `hol` | mathematics examples | `$PPDIR/bld/db` |
| `rbjhol.polydb` | `maths_egs` | the retro-specified HOL hierarchy | `$PPDIR/bld/db` |
| `spade.polydb` | `rbjhol` | SPaDE, one per checkout | the worktree root |

`zed.polydb` and `daz.polydb` also come from a full ProofPower build. SPaDE uses `hol` at present.

## Stage 1 — ProofPower

Set `$PPDIR` to the ProofPower repository root and source `$PPDIR/dev_env`. That sets `PPCOMPILER=POLYML`, `PPDATABASEPATH=.:$PPDIR/bld/db`, and `PPETCPATH=.:$PPDIR/bld/etc`.

`dev_env` does not export `PPDIR`. It reads `PPDIR`, defaulting internally to `$HOME/git/pp` for its own use, so `PPDIR` has to be set beforehand and stays set.

A full build then creates `hol.polydb`, `zed.polydb`, and `daz.polydb` in `$PPDIR/bld/db`.

This is what the ProofPower container does.

## Stage 2 — the SPaDE parents

In the SPaDE checkout, build on `hol`: `maths_egs.polydb`, then `rbjhol.polydb` on `maths_egs`.

```sh
make rbjhol.ldd
```

The rules are in `retro/retro.mkf`, which delegates to `retro/maths_egs/maths_egs.mkf` and `retro/np/rbj.mkf`. Both databases are copied into `$PPDIR/bld/db`, which is where stage 3 looks for them.

This stage is stable in normal work and is not repeated. It is idempotent because it is keyed on its **output**: the file `$PPDIR/bld/db/rbjhol.polydb` is the target, and the sub-make only runs when that file is absent. It used to be keyed on `rbjhol.ldd`, a gitignored sentinel in the checkout, so a fresh worktree, having no sentinel, repeated all of stage 2 and overwrote the shared databases.

It is what the SPaDE container provides: `build-spade-container.yml` runs `make rbjhol.ldd` at image build time.

## Stage 3 — the per-checkout database

Work on SPaDE happens in multiple branches and worktrees at once, so each worktree has its own `spade.polydb` in its root, a child of `rbjhol.polydb`. They do not clash.

For this to resolve, the worktree root must be on `PPDATABASEPATH` ahead of `$PPDIR/bld/db`. Sourcing `spade_env.sh` in the worktree root does that.

```sh
make spade.ldd
```

Run it from the **root** of the worktree. The database it writes is `spade.polydb` in that root, and it depends on `$PPDIR/bld/db/rbjhol.polydb` itself, so the shared parent is read, never rebuilt. `retro/retro.mkf` no longer has a stage 3 rule, and nothing writes `spade.polydb` into `$PPDIR/bld/db`, as [amms012.md](amms012.md) already required.

You do not have to remember to run it. The load rules in `common/rules.mkf` that run `pp -d spade` have the root's `spade.ldd` as a prerequisite and build it through that, so `make pa-build`, `make kr-test` or `make -C docs test` create the database first if it is absent. Since the prerequisite is a real file rather than an ordering trick, rebuilding the database also invalidates every component `*.ldd` sentinel beneath it, which is correct: a freshly created `spade.polydb` is empty of SPaDE theories.

`*.polydb` is gitignored, so removing the worktree removes its database.

## Deleting databases

| Target | Removes | Effect |
|---|---|---|
| `make ppdb-clean` | this worktree's stage 3 files, and `$PPDIR/bld/db/rbjhol.polydb` | stage 2 rebuilds for **every** worktree on next build |
| `make clean` | build products under the component directories only | nothing shared |

Nothing else deletes a database. There used to be `extraclean` targets; they have been removed. `pa-extraclean` deleted the shared `maths_egs.polydb` and `rbjhol.polydb` as well as the worktree's own `spade.polydb`, so a build started in `docs` forced all of stage 2 again for every worktree — the variables that named those paths are gone with it, so there is no route left by which a component build reaches the shared install. `make kr-extraclean` never worked: `kr/krci001.mkf` had no such target, only the root's pass-through rule.

`make clean` in `retro` is the one exception, and it is a manual target in a directory that is not part of `make test`. It still deletes `$PPDIR/bld/db/maths_egs.polydb` and `rbjhol.polydb`, so treat it as `ppdb-clean` and its equivalent.

Because stage 3 is keyed on the parent file rather than a sentinel, deleting the parent cannot leave a worktree believing it has an up to date parent. `make rbjhol.ldd` is the way to rebuild the shared parent deliberately.

## Environment

Two variables decide everything:

- `PPDIR` — the ProofPower root. Set by the user before sourcing `dev_env`, or baked into the container image with `ENV PPDIR=/proofpower-source`. `dev_env` does not export it.
- `PPDATABASEPATH` — set by `spade_env.sh` to `$SPADEHOME:$PPDIR/bld/db`, where `$SPADEHOME` is the root of the checkout containing the script.

`spade_env.sh` **derives** the path from `PPDIR` rather than inheriting and filtering the existing value. Sourcing is therefore idempotent, and moving between worktrees leaves exactly one checkout on the path. It requires `PPDIR` to be set, and says so if it is not.

Source `spade_env.sh` last if a script also sources `dev_env`, since `dev_env` sets `PPDATABASEPATH` to `.:$PPDIR/bld/db` and a leading `.` resolves against whatever the working directory happens to be at the time.

## Why the exact path matters

`pp_make_database` applies a built-in default search path only when `PPDATABASEPATH` is unset. A value set to a checkout root alone is therefore used verbatim, and the parent is not found — the failure presents as:

```
pp_make_database: database hol.polydb not found
```

This is why a container job that neither sources `dev_env` nor derives `$PPDIR/bld/db` fails while an interactive shell, which has `dev_env` in its startup, does not. It is also why a stale entry for another checkout on the path is a correctness hazard rather than a cosmetic one: same-named databases resolve by order, so the first entry wins.

---

Document ID: ampd013
Author: GitHub Copilot CLI (GPT-4.1)
Status: In progress
Related: [ampd004.md](ampd004.md), [amms012.md](amms012.md)
