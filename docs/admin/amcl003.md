# Session record: agentic team on the DGX Spark

**Document ID**: amcl003
**Client**: Principal
**Agent**: Grok Build (Grok 4.7)
**Purpose**: Project-manager liaison on how the local team works, and on the software the DGX Spark is to carry.

The endpoint is in the documents below. This log records where each decision was placed.

| Decision | Document |
| --- | --- |
| Roles, and the rule that separates architecture from design | [amms009.md](amms009.md) |
| Order of work, including early reflexive self-improvement in HOL, the move of formal development into SPaDE repositories, and onboarding as the later main thrust | [ampl006.md](ampl006.md) |
| Local agents by default, cloud Grok and Copilot where a frontier model is warranted, Copilot review on pull requests into `main`, GitHub Issues for bounded specialist subcontracts | [ampd009.md](ampd009.md) |
| Software baseline for this Spark | [amms010.md](amms010.md) |
| ProofPower in the development container checks HOL specifications until SPaDE can. The metatheory starting point is `spc001.pp`–`spc005.pp` in the ProofPower source `src/hol`. Two local models: one writes those specifications, one uses the MCP interface (abstract syntax as JSON). ARM images are a separate line: `proofpower_arm` and `spade_arm`, built on `ubuntu-24.04-arm`. The ARM regression is manual. Pull-request regression stays on the x64 image. | [amms010.md](amms010.md), [amms009.md](amms009.md), [ampl006.md](ampl006.md) |
| First local role cards, written before a model is installed: project manager, architect, philosopher. Each card has a job, a permitted range of documents, one acceptance check, and one trial. | [amms011.md](amms011.md) |
| Roles prepare in parallel. Architecture in HOL is the urgent role. Four evaluation tasks score candidate models. ProofPower in `kr/krci001.mkf` can check scripts; the HOL4 make path cannot. A HOL fine-tune is a LoRA experiment scored by ProofPower, not part of standing up the server. | [ampl006.md](ampl006.md), [amms010.md](amms010.md) |
| The method for writing a ProofPower HOL specification is [amms012.md](amms012.md). ProofPower is transitional and is not a deliverable. `retro/` is outside the project standards. Inference rules are to be executable, which is the first reflective self-improvement. | [amms012.md](amms012.md), [ampl006.md](ampl006.md), [amms011.md](amms011.md) |
| `retro/` is bootstrap, not SPaDE. HOL written for SPaDE in markdown is also bootstrap. A specification opens a theory with `new_SPaDE_theory`. The first specification is T-expressions, the lowest level architectural structure and a basis for the formal specification in ProofPower HOL of the SPaDE system, the logical system closely related to that in  `spc001`–`spc005`. Those documents are reference. The deductive system remains, expressed so that it is executable. | [tltd001.md](../tltd001.md), [amms001.md](amms001.md), [amms012.md](amms012.md) |
| A task has one branch and one worktree, cut from its parent meta-task and removed when its pull request is finished. The task states the files that may be changed. `AGENTS.md` is the same text on every branch. | [ampd004.md](ampd004.md) |
| The local model is kept contributing. The present work is HOL specifications, ProofPower proofs in SML and tactics, and Python. The Spark is idle most of the time, so quality of that work decides the model, and a slower model is acceptable when it does the work better. | [ampl006.md](ampl006.md) |
| The resident local model is `nvidia/Qwen3.8-Flash-Next-NVFP4`, served as `qwen3.8-flash-next` on `127.0.0.1:8000`. | [amms010.md](amms010.md) |
| The MacBook is the interactive front end; the Spark runs only agent sessions and services; no VS Code remote server on the Spark while the model is resident; the machines meet only through GitHub branches and pull requests. | [ampd009.md](ampd009.md), [amms010.md](amms010.md) |
| The Spark's key workloads — interactive work, delegated tasks, tuning runs, alpha-zero-like exploration, batch passes — and the roster of LLM specialists serving them, with how each is trained, judged, promoted, and given time on one resident-model machine. | [ampl009.md](ampl009.md) |

The existing admin categories were sufficient. No `ampm` series was opened.

---

Document ID: amcl003
Author: Grok Build (Grok 4.7)
Status: In progress
