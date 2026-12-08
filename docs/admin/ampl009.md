# Scheduling Work to the Local LLM: the Story

## Introduction

This is the story of how the project's work should flow onto the machines, now that the MacBook holds the interactive front end ([ampd009.md](ampd009.md)) and the Spark holds the resident model ([amms010.md](amms010.md)). It does not replace the procedures it links; it says how they fit together in time, so that the local model contributes continuously without fighting the interactive sessions for the same unified memory.

## The kinds of work

| Kind | Examples | Done by | Triggered by |
| --- | --- | --- | --- |
| Interactive design and discussion | Philosophy, architecture, hard specification, escalation | Cloud frontier models, principal present | The principal opens a session |
| Bounded autonomous repository work | HOL specifications, proofs through `pp-step`, Python to a stated check | The local model, as a task worker | A ready task issue ([ampd011.md](ampd011.md)), executed per [ampd010.md](ampd010.md) |
| Bulk document passes | Glossary linking and augmentation (`amcd001`–`amcd003`), hyperlink and consistency review | Scripts posting direct calls to the model API | The clock, at quiet hours |
| Model evaluation | The write and repair hold-out tasks, scoring candidates | Batch API calls, ProofPower and the tests as judge | On demand, or a scheduled pass ([ampl006.md](ampl006.md)) |
| Fine-tuning runs | A specification LoRA after a trial shows the gap | The `tune` profile, exclusive occupancy | Commissioned by hand, never concurrent ([ampl007.md](ampl007.md)) |
| CI and container work | PR regression in the SPaDE container | GitHub runners | GitHub events ([ampd001.md](ampd001.md)) |

The division of labour between local and cloud is already settled: local agents by default, cloud where a frontier model is warranted. What this document adds is *when* each runs, and by what mechanism it is woken.

## The mechanisms, in order of weight

1. **An interactive session** — a human or agent conversation, in tmux on the Spark or on the MacBook. Nothing is scheduled; it runs while someone attends it.
2. **A headless agent run** — `copilot-local -p "…" --silent` from a script: a complete agent turn with tools, exiting when done. Woken by `cron`, a systemd timer, or `at`. Non-interactive runs cannot ask permission, so a trusted task carries an approval flag.
3. **A batch script** — direct calls to `http://127.0.0.1:8000/v1` with no agent loop. This is the cheapest way to put the model to work over many documents, and vLLM batches concurrent requests well.
4. **In-session schedules** — `/every` and `/after` inside a live CLI session, for work tied to that conversation. Valid only while the session lives, which is why such sessions belong in tmux.
5. **GitHub-scheduled agents** — issues that call the coding agent, tested in the container on GitHub's machines. These cost the Spark nothing and suit work with no need for local state.

The resident model answers instantly at any hour, so no job needs to wait for a load-up; the constraint is not availability but contention, below.

## The story of an ordinary cycle

The day starts with the principal on the MacBook, VS Code local, opening the review queue. Overnight the Spark has been busy: a 23:00 batch pass ran the glossary scripts over the documents changed since the last run and opened a branch with its proposals; a 23:30 headless run took the next ready task issue — say, recasting a HOL specification — did its work in its own worktree, validated it, pushed, and opened a pull request. Both jobs are cron entries calling the same wrappers the interactive sessions use, so their environment is identical and their output is a reviewable branch, never a direct change.

The principal merges or comments. Comments become the next task issue. Meanwhile an interactive session in tmux window one continues a proof with `pp-step`, where the goal stack must survive between tactics — work no batch scheduler should own, because the thread of the discussion is the work itself.

At the weekend, or between task runs, an evaluation pass scores the resident model on the hold-out tasks, so the record of which roles it may hold ([amms011.md](amms011.md)) keeps up with the model that is actually installed. A tuning run, when commissioned, is booked like a room: the resident model is stopped, the run has the machine alone, and the result is judged by the same hold-out tasks.

Nothing on the Spark runs unattended that has not first been watched. Each kind of scheduled work is admitted in three steps — run it by hand once, run it scripted with the principal reading the log, then give it a time of day.

## Contention rules

- One heavy model is resident; every scheduled GPU job shares its memory and KV cache. Interactive sessions have first call during working hours; batch and evaluation jobs keep to quiet hours.
- ProofPower is CPU work beside the GPU, so proof checking and batch generation overlap without displacing the model.
- A worktree has one writer at a time ([ampd010.md](ampd010.md)); scheduled jobs take worktrees no session is using, and the main checkout stays on `main` ([ampd004.md](ampd004.md)).
- Scheduled output lands as branches and pull requests only. A cron job never merges.
- Any scheduled agent must be able to survive the connection that started it: cron and systemd, or tmux — never a terminal that closes with a VS Code window.

## Adoption

The first concrete steps, in order:

1. Give the glossary scripts (`amcd001.py`–`amcd003.py`) a nightly cron entry at a quiet hour, logging to a file, opening a branch.
2. Run one task of [ampd011.md](ampd011.md) through its whole cycle by hand, then as a headless `copilot-local` run under a timer, before any unattended scheduling ([ampd010.md](ampd010.md) Adoption).
3. Add a weekly evaluation pass once the hold-out scoring script exists.
4. Replace the fixed clock times with the issue-driven scheduler of [ampd011.md](ampd011.md) only when there is a steady supply of ready tasks.

---

Document ID: ampl009
Author: Copilot CLI (qwen3.8-flash-next)
Status: Proposal
Chat log: [amcl003.md](amcl003.md)
