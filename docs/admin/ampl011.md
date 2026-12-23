# Draft Plan: Staged Fine-Tuning Starting with Minimal-Processing CPT

This draft records a staged fine-tuning plan for ProofPower HOL specification and proof on the DGX Spark, starting from minimal-processing continued pretraining (CPT) and moving through structured supervised fine-tuning (SFT) to verifier-guided reinforcement learning (RL) via `pp-step`. It also flags conflicts with existing `docs/admin/` documents so they can be reconciled before runs begin.

## Strategy

Advance incrementally from low-preparation data to higher-structure, higher-signal training:

1. **Stage 0 — Baseline & environment check**
   - Verify `unsloth-spark:local` (`nvcr.io/nvidia/pytorch:25.11-py3`, CUDA 13; see [amms010.md](amms010.md)) with a GPU import, forward pass, and tiny LoRA step on `sm_121`.
   - Stop the resident `vllm` container before any GPU training run; the Spark's unified memory holds only one heavy GPU workload at a time.
   - Measure the base model on the held-out write and repair tasks in [ampl006.md](ampl006.md) before training, keeping all hold-out sources and dependencies out of every training split.

2. **Stage 1 — Continued Pretraining (CPT), minimal processing**
   - **Goal:** Expose a suitable medium base model to ProofPower user documentation, HOL specification/proof conventions, and SPaDE / `retro` project material with minimal preprocessing.
   - **Method:** **bf16 LoRA** (preferred over QLoRA on the Spark's unified memory for models up to ~32B, avoiding quantization noise while absorbing unfamiliar notation; reserve QLoRA for 70B+ if memory requires).
   - **Keep runs small and monitored:** The domain corpus is small (tens of MB), so use a modest learning rate and 1–2 epochs to limit overfitting and catastrophic forgetting; re-check against the baseline and general coding/maths prompts afterwards.

3. **Stage 2 — Supervised Fine-Tuning (SFT), structured extraction**
   - **Goal:** Teach task-following for specification writing, proof construction, and repair.
   - **Why preprocessing is needed:** Raw `.pp` files pack material in ways that obscure proof structure (e.g., proofs embedded inside SML structures, multi-step proofs compacted into a single `tac_proof`). Extract and unpack only the HOL-relevant material into clean `(context/goal, completion)` JSONL pairs.
   - **Data sources:** Selected ProofPower HOL specification and proof sources (not the SML implementation files), SPaDE HOL specs, and controlled repair pairs. `zed` and `daz` proofs are optional secondary sources for tactic fluency.

4. **Stage 3 — Reinforcement Learning (RL) via `pp-step`**
   - **Goal:** Move beyond static scripts to interactive multi-step proof search.
   - **Mechanism:** Present a goal in an isolated ProofPower database context using `pp-step` ([amcd005.py](amcd005.py)); allow the model to issue proof steps interactively; supply terminal reward/feedback when the proof completes, fails, or times out.
   - **Prerequisite:** A rollout and trajectory-recording harness wrapping `pp-step`.

## CPT Corpus Selection

The target skill is **ProofPower HOL specification and proof**, not implementing ProofPower in SML.

| Source | Role in CPT | Notes |
| --- | --- | --- |
| ProofPower **reference manual `.tex`** (extracted from `dtd` files) | **High-priority user docs** | Much higher information density for *users* of the system than raw `.pp` files, which are mostly SML implementation. Requires generating/locating the `.tex` output (currently 0 `.tex`/`.pdf` files exist under `~/git/pp/bld`). |
| Selected ProofPower `.pp` files (`~/git/pp/src`) | Selective spec & proof source | ~493 `.pp` files (~15.8 MB) exist, but most are ProofPower's SML implementation and are not desired training targets. Filter to HOL specification, proof, and user-guide documents (and consider `spc001.pp`–`spc005.pp`). |
| `~/git/SPaDE/docs` (`.md`, hand-authored `.tex`) | Target project context | Exclude `ampl006.md` hold-out material and any test fixtures. |
| `~/git/SPaDE/retro` (`.pp`, `.doc`, `.sml`, standalone `.tex`) | Historical HOL & `maths_egs` / `np` corpus | Currently includes 80 `.pp`, 48 `.tex`, 38 `.sml`, and 29 `.doc` files. |
| **Exclude:** PDF builds | — | Text extraction mangles ProofPower extended characters, symbols, and layout; adds noise relative to `.tex`/`.pp`. |
| **Exclude:** `.ldd` build logs | — | Output-only logs; they omit the inputs that produced them and are weak training signal compared to source and interactive trajectories. |
| **Exclude:** `.polydb` and binary/build artefacts | — | Not text training material. |

All datasets and training outputs remain outside the SPaDE worktree under `~/.local/share/llm-stack/data/` and `~/.local/share/llm-stack/output/` ([amms010.md](amms010.md)).

## Format & Unsloth Tooling

- **Container:** Use `unsloth-spark:local` directly via Python/CLI with a host bind mount.
- **Unsloth Studio:** Not required for Stage 1–2. Only consider adding it later if a browser UI for synthetic prose-to-QA recipes or training monitoring is wanted; if run on the Spark, bind it off port `8000` to avoid colliding with `vllm`.

## Conflicts with Existing `docs/admin/` Documents

| Topic | Existing docs | This draft plan | Resolution needed |
| --- | --- | --- | --- |
| **Trainer path** | [ampl007.md](ampl007.md), [ampl008.md](ampl008.md) (Phase 0), and [ampl009.md](ampl009.md) specify the unbuilt `tune` Compose profile as primary and Unsloth as fallback. | Uses `unsloth-spark:local`, which is already installed in [amms010.md](amms010.md). | Confirm Unsloth as the active trainer and update `ampl007`–`ampl009` (or retire the `tune` fallback wording). |
| **First objective (CPT vs SFT)** | [ampl007.md](ampl007.md)–[ampl010.md](ampl010.md) go straight to SFT on extracted specs/proofs and repair pairs. | Starts with **minimal-processing CPT** before structured SFT. | Decide whether CPT is formally Phase 1 (before SFT) and keep baseline measurement before it. |
| **ProofPower corpus scope** | [ampl007.md](ampl007.md), [ampl008.md](ampl008.md), and [ampl010.md](ampl010.md) point broadly at the ~520 `.pp` files (including `zed` and `daz`) and do not mention the reference manual `.tex`. | Prioritises the **`dtd`-derived reference manual `.tex`** and **HOL-relevant `.pp` files** only, excluding SML implementation files; treats `zed`/`daz` as optional secondary material. | Agree on the exact inclusion list of `.pp` files and build/locate the reference manual `.tex`. |
| **`retro/` corpus** | Omitted from the initial inventory table in [ampl008.md](ampl008.md) Phase 1. | Explicitly includes `SPaDE/retro` (`maths_egs`, `np`). | Confirm inclusion and hold-out boundaries for `retro/`. |
| **Build logs (`.ldd`)** | [ampl008.md](ampl008.md) Phase 1 lists full build logs as potentially useful for theorem/proof boundaries. | Excludes `.ldd` files as output-only and uninstructive. | Update `ampl008.md` to record `.ldd` as provenance-only or excluded from training. |
| **Evaluation-before-tuning gate** | [ampl007.md](ampl007.md), [ampl008.md](ampl008.md) Principle 1, and [ampl010.md](ampl010.md) Step 4 require measuring the baseline before any training. | Retains the baseline check as Stage 0 before CPT. | Keep aligned; decide the minimal baseline script needed before Stage 1 runs. |
| **`pp-step` status** | [ampl007.md](ampl007.md) implies the step interface/harness is unbuilt; [ampl010.md](ampl010.md) cites [amcd005.py](amcd005.py). | Uses existing `amcd005.py` as the base; only the multi-step RL rollout/recording harness remains to be built. | Update `ampl007.md` wording to distinguish `pp-step` (`amcd005.py`) from the missing RL harness. |
| **LoRA vs QLoRA** | Existing docs treat LoRA and QLoRA as interchangeable defaults. | Prefers **bf16 LoRA** for up to ~32B on 128 GB UMA; QLoRA only for larger bases. | Confirm once the target base model size is chosen. |

## Open Decisions Before Stage 1

1. Which base model and revision to use for Stage 0–1.
2. Whether to generate the ProofPower reference manual `.tex` locally (in the ProofPower container or `~/git/pp`) before packing CPT data.
3. Exact filter for which `.pp` files in `~/git/pp/src` belong in Stage 1 (excluding SML implementation files) and whether `zed`/`daz` are in or deferred.
4. Hold-out split boundaries across `SPaDE/` and `retro/` (ensuring [ampl006.md](ampl006.md) tasks stay cleanly separated).

---

Document ID: ampl011
Author: GitHub Copilot CLI (gemini-helium)
Status: Draft
