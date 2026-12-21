# Fine-Tuning First-Phase Planning

## Purpose

Reconcile the discussions and proposals for incremental fine-tuning of LLMs in the context of the SPaDE project and translate them into actionable task descriptions for the first training phase, covering installation of necessary software, preparation of training data,  configuration of the training environment, and execution of the training process.

Commission the detailed planning of the first training phase defined in [ampl010.md](ampl010.md): one medium-sized model trained on the ProofPower build and the SPaDE specifications for HOL specification and proof, checked by ProofPower, promoted by a held-out suite.

Two deliverables. The first is documentary: make the existing plans agree with the occupancy policy and the phase scope, which this note's §Background states. The second is operational: write the task descriptions that turn that phase into work an agent can pick up, in the format the project is settling on.

This note is a briefing for a cloud frontier model with no access to the reasoning that produced these decisions. Read it before the repository, not after.

## Background

SPaDE is a formal knowledge repository with deductive reasoning supported by focal AI. Its logic is HOL, a polymorphic higher-order logic descended from Church's simple theory of types, with enhancements originating in Cambridge HOL (now HOL4) replicated in ProofPower, and hol-light, and some minor tweaks specific to SPaDE (T_ex literals, strong infinity). The hardware is one DGX Spark: a GB10 (Grace Blackwell, `sm_121`), `aarch64`, about 121 GiB of unified memory, modest memory bandwidth, one person's single GPU, intended to be working continuously.

The following are settled.

**Incremental fine-tuning is the method.** A frozen base checkpoint, one adapter per increment, replay of older data in each round, a fixed regression suite gating promotion, all adapter versions retained for rollback. Full-weight continual training is not the default.

**The verifier replaces the judge.** ProofPower accepts or rejects a script, so a model output does not need a model to grade it. Forgetting is measured as a drop in acceptance on material the base handled. This is what makes an unattended loop trustworthy.

**ProofPower and SPaDE are two harnesses, not one abstraction.** SPaDE shares ProofPower's foundational logic but departs from the LCF paradigm: not implemented in ML, HOL as metalanguage, python and first implementation language, MCP as end interface, and a reasoning interface designed contractually rather than through proof objects. What survives the transition is repository ingestion into logic-level form, the training infrastructure, and the evaluation method. What is disposable is the ProofPower harness beyond checking, and any model trained to emit ML tactics. Store terms, definitions, theorems and dependencies canonically, with tool-specific traces in a separable layer.

**Occupancy.** Work is scheduled to four levels — cloud frontier, large local, medium local workhorse, small local supervisor. The loaded model follows the outstanding workload; model switching is routine, not exceptional. One heavy model at a time; a medium workhorse one at a time, optionally with a small supervisory model beside it. The large model never shares the machine. The measured fact behind this: the current resident large model occupies about 102 GiB of 121 GiB, so any earlier three-tier co-residency plan is void.

**Adapter serving.** Two routes are available in principle: merge the adapter into the base and reload, or keep the base resident and select the adapter per request. No adapter has been promoted by either route yet, since the training profile has never been built; the first is the selected policy for the first promotion. The serving software supports the second, which is untested against this machine's quantized checkpoints. Treat it as an experiment with a named outcome, not as an assumption.

**Where LLMs sit, and where they do not.** SPaDE makes no internal use of language models. LLMs serve SPaDE development, and external work such as onboarding and outreach, which reaches SPaDE through the MCP interface. Internally, the deductive intelligence is layered alpha-zero-style policy and value networks, structured along the hierarchy of logical contexts, each of which is a perfect information space that needs no language model ([di/README.md](../../di/README.md), [tlad007.md](../tlad007.md)). This is a trust feature: SPaDE is intended to be a reliable touchstone for declarative truth, alongside the signature and trust-lattice mechanism of [tlad003.md](../tlad003.md) and [tlad013.md](../tlad013.md). Nothing in this phase proposes inference inside the system. MCTS is not ruled out as a method for training specialist LLMs, which is external work; that is a different application from the focal hierarchy.

**Phase one is deliberately narrow.** Scheduling machinery stays at its present level until the single-medium-model capability is established or refuted. Proof search, MCTS and policy/value training, per-context adapter families, the MCP adapter, and workload-driven switching across more than one specialist are all deferred, and the deferral is the point.

## Machine facts, measured on 12 December 2026

| Item | State |
| --- | --- |
| Resident service | vLLM 0.33, container `vllm`, image `qwen38-flash-dgx:v0.33`, serving `qwen3.8-flash-next`, up 12 days |
| GPU footprint of the resident model | about 102 GiB, from the compute account of the serving process |
| Host memory | 109 GiB used of 121 GiB; swap in use |
| Other checkpoints on disk | `Qwen3.6-35B-A3B-NVFP4` 22 GiB, `gpt-oss-120b` 61 GiB, `Qwen3-32B-AWQ` in the HF cache |
| Small models | none installed. Ollama 0.34.4 is present with a working CUDA backend for this chip, and runs on CPU only because the resident model leaves no GPU memory for a second context; see `amms010.md` §Ollama on this machine |
| `tune` profile | specified in `~/.local/share/llm-stack/compose.yaml`, never built; `data/` and `output/` empty |
| Checkpoint read throughput | 11.7 GB/s measured with direct reads, so weight loading is seconds and engine startup dominates |
| Check loop | `pp-step` at `docs/admin/amcd005.py`, implemented, tested by `amte001.py` |
| Scheduled work | one cron job: monthly glossary discovery, `~/bin/glossary-stage1.sh` |

Verify anything in this table that a task depends on before building on it; the machine changes.

## The documentary work

The plans in `ampl006`–`ampl010` were written in sequence and carry their seams. Make them read as one programme with one ordering. Specifically:

- `ampl008.md` opens with a Phase 0 that builds the training environment. `ampl010.md` puts inventory, extraction, indexing and a frozen baseline ahead of any training. Resolve the ordering in one place and have the other point at it.
- State the shared-versus-disposable split, in §Background above, somewhere it governs the data work. `ampl008.md` Phase 3 records per-example provenance and does not require the layering.
- The task hierarchy root in `amtd000.md` links `mcp/mcptd000.md` and `out/outtd000.md`, which do not exist, and gives the onboarding path as `int/` where the directory is `in/`. Its §Near Term Priorities is empty. Repair it and populate it, since the hierarchy is what lets work be delegated without day-to-day direction.
- `ampd011.md` says of itself that it is not yet in an acceptable state. Either bring it to a state where a task can run through it or mark what blocks it.
- Retrieval has no home in the documentation. The decision is that the agent harnesses need no vector store — agentic search over a well-structured repository suits a formal repo, because names are exact strings and embeddings handle HOL notation badly — and that headless workers get lexical search. Record it, and note that "embedding" in SPaDE prose means semantic embedding of a logic, so this must say *vector retrieval*.
- Interaction logging is undescribed. The ordinary record of a delegated job — prompt, context read, output, checker verdict, and the human accept or reject with its reason — is the cheapest source of the future corpus. Name where it lives; `amms010.md` puts datasets and outputs outside the worktree and those directories are empty.

## The task descriptions

Write them for the agents that will run them, in the format `ampd004.md` and `amms013.md` describe: goal and scope, the paths that may be touched, context pointers chosen deliberately rather than left to search, acceptance checks that run mechanically, limits (compute, time, frontier spend, PR size, stop conditions), escalation as a recorded output type rather than a guess, and a status log. One branch and one PR per step.

Derive them from the `ampl010.md` sequence. Each should be small enough to complete in one window, and each should name the level of model from §Background that its work needs. The candidate work items, in dependency order: the corpus manifest and inventory; the logic-level extraction with the separable tactic layer; the theory and symbol index; the baseline freeze against the `ampl006.md` tasks; the dataset build; the first adapter run; the gating and promotion run; and the five measurements in `ampl010.md` §What must be measured, which are what the later scheduling phase will consume.

A task whose acceptance check cannot be run mechanically is a task that will be graded by the agent doing it. Fix that before writing the task.

## Not in this task

No training run, no dataset, and no code beyond the tooling a task description commissions. No change to the reasoning interface design, which is not yet designed. No expansion of the specialist roster. No new serving infrastructure for the multi-adapter experiment beyond stating it as an experiment. Nothing that assumes a permanent occupancy pattern.

## Governance

`AGENTS.md`, `docs/admin/amtd*`, the evaluation sets, and CI configuration are not to be edited by a worker to make its own acceptance easier. The checker decides correctness of a script; a reviewing model may only filter what cannot be checked mechanically, and it never stands in for the principal on design intent. Draft pull requests only. Nothing merges from a scheduled run.

---

Document ID: amtd007
Author: Grok Build (Grok 4.7)
Status: Ready
