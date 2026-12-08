# LLM Specialists: Training and Applying Them on the Spark

## Introduction

The plan series already has the tuning research programme ([ampl008.md](ampl008.md)) and the preliminary proposal for two adapters ([ampl007.md](ampl007.md)). This is the operational story that sits on top: the workloads the Spark is expected to carry, the specialists that serve them, how each is trained, and how a machine with one GB10 and about 121 GiB of unified memory — one heavy model resident at a time — finds the time to build and use them all.

A specialist is a base model plus what is trained onto it: an adapter, a search policy and value estimate, or both. It is applied either as a served model (an agent or harness posts to it) or as the evaluator inside a search. Each has its own judge — ProofPower, the MCP server, the test suite, or the checker in a proof space — and each is admitted to its role by measured results, per the evaluation-before-tuning principle of [ampl008.md](ampl008.md).

## The workloads

1. **Interactive work on the Spark itself.** The principal and a copilot session in tmux, against the resident model, on any aspect of the project. Highest priority when a human is present.
2. **Delegated specification and coding tasks.** Bounded autonomous work by local task workers per [ampd010.md](ampd010.md) and [ampd011.md](ampd011.md), one worktree each, output as pull requests only.
3. **Specialist training.** LoRA/QLoRA runs in the `tune` profile, commissioned when a held-out suite shows a measured gap. Exclusive occupancy.
4. **Alpha-zero-like exploration.** MCTS in deductive proof spaces — the focal method of [tlad007.md](../tlad007.md) — run as self-play and independent exploration, the project's largest and most distinctive compute load.
5. **Bulk document passes.** Glossary, hyperlink and consistency work over the repository: many cheap model calls, few consequences if wrong, ideal for quiet hours.

## The roster

| Specialist | Serves | Trained by | Judged by | Applied as |
| --- | --- | --- | --- | --- |
| Generalist (resident) | 1, 2, 5 | none beyond base; prompt and context engineering | human review, validation commands | served model; interactive and headless agents |
| Specifier | 2, architect work | supervised scripts + repair pairs, then verifier-guided trajectories (ampl008 Phases 3–5) | ProofPower acceptance | adapter on the generalist's base |
| Proof searcher | 4 | MCTS self-play and exploration, policy/value from checker-supervised outcomes | proof success within fixed budgets | policy and value calls inside the search harness |
| Repository operator | later 2, KR onboarding | accepted/rejected MCP call logs, once the server settles (ampl008 Phase 6) | server round-trip validation | adapter; tool-using agent |
| Code generator | 2 | prompting from literate specifications first; tune only if trials show a gap | bisimulation of constructive cases | served model, task-worker mode |
| Onboarder | corpus migration | few or none — the generalist with scripted extraction | rebuild and re-check of the theories it emits | batch headless runs |

The MCP operator's own account is in [ampl007.md](ampl007.md): left untrained while the interface moves. The generalist is what the roster is built *on*: the base checkpoint stays immutable and every adapter is kept separate (ampl008 Principle 5).

## How each is trained and applied

**Generalist.** The current resident `qwen3.8-flash-next` ([amms010.md](amms010.md)). It is the default application mode for workloads 1, 2 and 5 — a `copilot-local` session for interaction, a headless `copilot-local -p` run under cron or a timer for delegated tasks, direct `/v1` batch calls for document passes. It is promoted by being the best scoring baseline; it is never displaced by an adapter that fails a regression check.

**Specifier.** Trained exactly as ampl008 lays out: supervised pass over the `hol`, `zed` and `daz` literate sources, then controlled repair pairs, then trajectories from the `pp-step` harness. Applied as the resident model — generalist weights with the specifier adapter merged — during specification-heavy task windows and architect sessions. Its standing evidence is the write and repair hold-out suite of [ampl006.md](ampl006.md) and the ProofPower acceptance rates ampl008 requires.

**Proof searcher.** This is where the alpha-zero pattern lands. A context is a perfect information space; the search tree is tactic application; the evaluator is the checker. The loop has three phases and they do not share memory, so they take turns on the machine:

1. *Exploration*: serve the current policy (base plus adapters, or the generalist to start), run MCTS over open goals with a bounded visit budget, let ProofPower or a SPaDE kernel judge each terminal node. GPU generation and CPU checking pipeline naturally. Every completed session — accepted steps, refusals, stuck stacks — lands in the trajectory store as ampl008 Phase 3 data. This is the background hum: nightly windows now, longer ones as the focal programme matures.
2. *Training*: a booked exclusive slot — stop the resident model, fine-tune policy and value on the accumulated trajectories, start from a smaller base so steps come back quickly.
3. *Evaluation*: the new searcher plays the held-out problem set against the previous snapshot at matched budgets. It is promoted only by winning, and the losing checkpoint is kept for the record.

Amortified search is the point: a strong policy makes tomorrow's exploration cheaper, which is the project's own version of the singular-focus acceleration in [tlad007.md](../tlad007.md).

**Repository operator, code generator, onboarder.** Each follows the same admission test: prompt the generalist with the task class, measure, and train an adapter only for the failures that repeat. Applied in headless task runs against their respective judges.

## A week on the Spark

Weekday daytime belongs to interactive work: a `copilot-local` session in tmux window one, a `pp-step` proof session in another, task workers arriving as issues in between. Headless task runs fire at :00 past the hour only when a task is ready; they queue behind an interactive session, never beside it.

Nights are batch time: the glossary pass at 23:00, the ready-task queue drained headless around midnight, exploration windows from 01:00 — the policy model resident, the checker running on Grace CPUs beside it, trajectories accumulating.

Weekends hold the booked events. Saturday: a training run — specifier adapter, or a policy/value refresh from the week's trajectories — with the resident serving model stopped and nothing else scheduled. Sunday: the held-out evaluation of whatever trained, reports committed, promotions decided by the principal. Any training that loses its evaluation simply leaves the roster unchanged; the record says why.

## Occupancy and promotion rules

- Interactive presence outranks everything; a human at a terminal owns the resident model.
- One heavy model resident. Windows are booked, not contended: exploration and batch serve the resident policy; training stops it; the swap is itself a scheduled act.
- Exploration must never block on training or vice versa: trajectories are a store with a growing watermark, not a hand-off.
- Promotion of a specialist needs the held-out suite, a regression pass on general work, and the experiment record ampl008 requires. Everything else stays in the store for the next run.
- Delegated and batch work touches the repository only through branches and pull requests ([ampd010.md](ampd010.md)); a scheduled job never merges.

## Adoption

In order, each step watched before it is trusted:

1. Run the `tune` profile smoke test (ampl008 Phase 0) and freeze the generalist's baseline scores.
2. Put the ready-task queue on a headless timer; one job, logged, mornings reviewed.
3. Nightly batch passes over the documents.
4. Build the trajectory harness (`pp-step`, recording); exploration windows start small — bounded visits on a handful of open goals.
5. First specifier adapter after Phase 2 shows the gap; first policy/value run after trajectories have accumulated for a month.
6. Only then is the weekly rhythm above the standing story rather than the aspiration.

---

Document ID: ampl009
Author: Copilot CLI (qwen3.8-flash-next)
Status: Proposal
Chat log: [amcl003.md](amcl003.md)
