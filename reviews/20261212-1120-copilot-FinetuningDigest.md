# Digest: fine-tuning and Spark delegation — Claude conversation against the SPaDE docs

Source: shared conversation [claude.ai/share/4abfcf47-3d56-434f-a585-2c41507249f0](https://claude.ai/share/4abfcf47-3d56-434f-a585-2c41507249f0), transferred into this session on 12 December 2026 and read against `ampl006`–`ampl009`, `amms009`–`amms013`, `ampd009`–`ampd012`, `amtd000`–`amtd006`.

Machine facts checked while digesting: this host is the Spark (GB10, `aarch64`, 121 GiB unified, about 109 GiB in use); container `vllm` (`qwen38-flash-dgx:v0.33`, serving `qwen3.8-flash-next`) has been up 12 days; the `tune` profile exists in `~/.local/share/llm-stack/compose.yaml` but no tune image is built, and `data/` and `output/` are empty; `pp-step` (`docs/admin/amcd005.py`, `amte001.py`) is implemented and indexed, per the Ready task [amtd006.md](../docs/admin/amtd006.md).

## 1. The endpoint of the conversation

1. Incremental fine-tuning over long periods is workable in this shape: frozen base, one LoRA adapter per increment, replay of older data, a fixed regression suite gating promotion, hot-swap serving, retained checkpoints for rollback. Full-weight continual training is not the default.
2. A verifying kernel changes the usual advice. The checker, not a judge model, decides; forgetting is measured as a drop in proof success on old theorems; the loop is expert iteration — attempt, check, train on what was accepted.
3. ProofPower and SPaDE are two harnesses, not one abstraction. Shared: repository ingestion into a logic-level form, the training infrastructure (data build, LoRA rounds, adapter registry, gating, serving, scheduling), and the evaluation method (dependency-ordered held-out splits, success within a fixed budget). ProofPower-specific and disposable: the harness beyond checking, and tactic-level models.
4. Keep stored data logic-level, with tool-specific material such as tactic traces in a separate layer, so the corpus survives the move to SPaDE.
5. Because the reasoning interface is not yet designed, fine-tuning is a later refinement. The short-term aim is the apparatus for delegating work to the Spark, in service of advancing the specifications.
6. Order of work: serving plus retrieval; a minimal ProofPower check service; a boring job queue with results on branches and a morning digest; logging from the very first job; an evaluation set before any training; one small LoRA to prove the whole loop; day/night scheduling.
7. Explicitly deferred: proof-search infrastructure, per-context adapter families, anything tailored to the SPaDE interface.
8. On retrieval: no vector store for agent harnesses. Agentic search over a well-structured repository (root instructions, per-directory READMEs, a generated index of theories, definitions, theorems and dependencies, explicit context pointers per task) does the work; headless workers get lexical search. Note that "embedding" in SPaDE docs means semantic embedding of a logic ([tlad015.md](../docs/tlad015.md), [tlph010.md](../docs/tlph010.md)), so documentation should say *vector retrieval* to avoid a collision.
9. Local models inside a harness have the harness's tools but not the frontier model's planning; delegate to them with the context named in the task, and reserve open-ended exploration for large local or frontier models.
10. Guardrails for staged autonomous work: one branch and one PR per task step; deterministic checks in CI before a reviewer model; task definitions, evaluation sets, CI config and instruction files protected from agent edits; a cap on open PRs per thread; author and reviewer models different where possible; "decision needed" recorded as its own output type.

## 2. What the docs already carry

| Conversation point | Already in |
| --- | --- |
| Evaluation before tuning, checker as judge, provenance, separate adapters, small reversible changes | [ampl008.md](../docs/admin/ampl008.md) Principles 1–6 |
| LoRA/QLoRA default, one heavy resident model, a tune does not overlap serving | [ampl007.md](../docs/admin/ampl007.md), [amms010.md](../docs/admin/amms010.md) §Assessing a HOL fine-tune |
| Expert iteration, MCTS, policy and value, promotion by winning | [ampl009.md](../docs/admin/ampl009.md) §Proof searcher |
| Roster, workloads, occupancy and promotion rules, week rhythm, adoption order | [ampl009.md](../docs/admin/ampl009.md) |
| Headless task runs, one worktree per task, pull requests only, never merges | [ampd010.md](../docs/admin/ampd010.md), [ampd004.md](../docs/admin/ampd004.md), [ampd009.md](../docs/admin/ampd009.md) |
| Held-out write and repair tasks | [ampl006.md](../docs/admin/ampl006.md) §Architectural evaluation |
| Theory-level splitting, not random | [ampl008.md](../docs/admin/ampl008.md) Phase 3 |
| MCP adapter left untrained while the interface moves | [ampl007.md](../docs/admin/ampl007.md), [ampl009.md](../docs/admin/ampl009.md) |
| ProofPower is transitional, not a deliverable | [ampl006.md](../docs/admin/ampl006.md) §Checking HOL |
| A check service | already built as `pp-step` plus the `make`/`.ldd` load path ([amtd006.md](../docs/admin/amtd006.md), [amms012.md](../docs/admin/amms012.md), [ampd012.md](../docs/admin/ampd012.md)) |
| Structured task records, schema trial | [amms013.md](../docs/admin/amms013.md) |
| A scheduled unattended job as the working example | [amtd005.md](../docs/admin/amtd005.md), [ampd007.md](../docs/admin/ampd007.md) Stage 1 |

## 3. What the conversation adds, or leaves in tension

1. **Shared versus disposable is not written down.** The docs say ProofPower is transitional, but nowhere state which parts of the tuning apparatus survive into the SPaDE era (ingestion, training infrastructure, evaluation method) and which do not (the ProofPower harness beyond checking, tactic-level models). This is the clearest addition.
2. **Data layering.** [ampl008.md](../docs/admin/ampl008.md) Phase 3 records per-example provenance but does not require a canonical logic-level serialization with tool-specific traces in a separable layer.
3. **Retrieval has no home.** No admin document states the vector-retrieval decision, the generated symbol and theory index, or per-directory README sufficiency for agent navigation. [amtd000.md](../docs/admin/amtd000.md) §Local Software Stack names choosing and tuning models, not context supply.
4. **Interaction logging.** Trajectories are captured by a search harness; the ordinary record of a delegated job — prompt, context read, output, checker verdict, and the human accept or reject with its reason — is not specified anywhere. It is the cheapest source of the future corpus, including Phase 3 repair pairs.
5. **The queue is described but not built.** [ampl009.md](../docs/admin/ampl009.md) sets the rhythm; [ampd011.md](../docs/admin/ampd011.md) says of itself that it "is not yet in an acceptable state"; `amtd000` §Near Term Priorities for Administrative Work is empty. There is no runner and no task-file format in use — one cron job only.
6. **Model occupancy is in tension.** The conversation assumes a large resident model plus co-resident mid-size and small models sharing one base with hot-swapped adapters. The docs commit to one heavy model resident at a time with booked windows ([amms010.md](../docs/admin/amms010.md), [ampl009.md](../docs/admin/ampl009.md) §Occupancy). Observed here: 109 GiB in use with the single resident model. This needs either an amendment or an explicit rejection.
7. **Ordering.** [ampl008.md](../docs/admin/ampl008.md) opens with Phase 0, building the tune profile. The conversation puts serving, retrieval, check, queue and logging first, and treats the first LoRA as deliberately small and late. `ampl009` §Adoption is close to that order, and lacks only the retrieval and logging steps.
8. **Task hierarchy is incomplete.** [amtd000.md](../docs/admin/amtd000.md) links `mcp/mcptd000.md` and `out/outtd000.md`, which do not exist, and gives the onboarding path as `int/intd000.md` where the directory is `in/`. The hierarchy the conversation takes for granted is only partly there.
9. Minor, uncontroversial additions: safety and behaviour drift re-checked each round; general coding and maths prompts beside the held-out suite (both already implicit in Phase 4).

## 4. Candidate tasks

| ID | Task | Where it lands | Acceptance | Depends |
| --- | --- | --- | --- | --- |
| T1 | Record the shared/disposable split and the resulting order in `ampl007`–`ampl009`; state the vector-retrieval decision | `docs/admin/ampl*.md` | architect and principal agree the docs state one ordering | — |
| T2 | Repair the task hierarchy root: create `mcp/mcptd000.md` and `out/outtd000.md`, fix the `int/` link, populate §Near Term Priorities | `amtd000.md` etc. | links resolve; every subsystem directory has a td000 | — |
| T3 | Task-file format for queue and hierarchy nodes: goal, scope, context pointers, acceptance checks, limits, escalation, status log, with an `amms013` YAML record beside the markdown | new `ampd013.md`, `amms013.md` | three tasks written in it, one run start to finish | T2 |
| T4 | Ready-task queue: file or SQLite queue, headless worker, branch per task, morning digest, "decision needed" as its own output | `docs/admin/` scripts plus systemd or cron | one scheduled job opens a draft PR unattended and the digest appears | T3 |
| T5 | Interaction log: schema, writer, storage outside the worktree, recorded from the first queued job | `ampd010.md`, `amms010.md` | a job's prompts, context, outputs, verdicts and one human decision are recoverable from the log | T4 |
| T6 | Generated index of theories, definitions, theorems and dependencies, rebuilt by a make target; check per-directory READMEs | `docs/`, `kr/`, `dk/`, `di/`, `in/` | index rebuilds clean; a worker given only pointers completes a navigation task | T2 |
| T7 | Check service: wrap the existing load path in one labelled, disposable, sandboxed command with timeout and memory limits | `docs/admin/amcd006.py` (candidate) | a faulted script yields the checker error, an accepted one yields success; harness test passes | — |
| T8 | Freeze the baseline: run the `ampl006` suite and repair variants against the resident model, checker as scorer | `ampl008` Phase 2 report | scores recorded with environment, prompts and tool settings | T7 |
| T9 | Occupancy decision: co-resident mid-size and small adapters, or one heavy resident with booked windows | `amms010.md`, `ampl009.md` | memory and tokens/s measured either way; the docs state one rule | T8 |
| T10 | `tune` profile smoke run (Phase 0) and the first small LoRA that proves build–train–evaluate–promote–rollback | `ampl009` §Adoption 1 and 6 | an adapter promoted or rejected with a full experiment record | T8, T9 |
| T11 | Corpus extraction from `$PPDIR` into logic-level records with a separate tactic layer, plus the Phase 1 manifest | `in/` or `docs/admin/` code | examples reproduce; held-out theories excluded and listed | T6, T7 |

## 5. Decisions to take before tasks are written

1. Occupancy: co-resident smaller models and multi-adapter serving, or "one heavy model resident, windows booked". Everything about day-versus-night work follows from this.
2. Where the corpus and the logs live: outside the worktree per `amms010`, or versioned manifests and small extracts in the repository. "Log everything durable" needs a named place.
3. The queue's front end: terminal on the Spark, frontier chat handing jobs down, or both; and whether frontier spend is capped per task as a documented limit.
4. Which thread owns the generated index — administrative tooling, or knowledge onboarding.

---

Document ID: 20261212-1120-copilot-FinetuningDigest
Author: GitHub Copilot CLI (gpt-4.1)
Status: For discussion
