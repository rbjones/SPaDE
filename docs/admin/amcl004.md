# Chat log: occupancy policy and the first training phase

**Document ID**: amcl004
**Client**: Principal
**Agent**: Grok Build (Grok 4.7)
**Purpose**: Digest a Claude conversation about incremental fine-tuning, read it against the existing plans, and settle what the Spark may hold resident while the first tuning phase runs.

The conversation digested here ran from whether LLMs can be fine-tuned incrementally while the partially trained increments are served, through the shape a one-GPU 24/7 programme takes, to the two-harness conclusion that SPaDE and ProofPower imply. `reviews/20261212-1120-copilot-FinetuningDigest.md` reads the same conversation against the plans and lists what they already carried and what was missing; it is not yet on `main`.

This session resolved the occupancy question that digest left open, and set the first phase.

| Decision | Placed in |
| --- | --- |
| Occupancy is not a fixed pattern. Work is scheduled to four levels — cloud, large local, medium local workhorse, small local supervisor — and the loaded model follows the outstanding workload. A medium workhorse runs one at a time and may be co-resident with a small supervisory model. The large model runs alone. | [ampl009.md](ampl009.md) §Occupancy and promotion rules |
| The serving endpoint keeps one stable name across a model switch, so routine switches do not re-point clients. The small supervisory model holds its own port. | [amms010.md](amms010.md) |
| An adapter can be served two ways. Merge and reload is the policy for the first promotion; neither route has run yet. Multi-adapter serving, where the base stays resident and the adapter is selected per request, exists in the serving software and is untested against this machine's quantized checkpoint. | [ampl007.md](ampl007.md) §Serving an adapter |
| The Specifier specialist reaches the served model by either route, not by merging alone. | [ampl009.md](ampl009.md) §How each is trained and applied |
| SPaDE makes no internal use of language models. LLMs serve development and external work through MCP; internally the deductive intelligence is layered alpha-zero-style policy and value networks over the hierarchy of logical contexts. The trust motive is that SPaDE is a touchstone for declarative truth. The Proof searcher in the roster is a development tool, not the focal hierarchy. | [amtd007.md](amtd007.md), [ampl009.md](ampl009.md) §How each is trained and applied |
| The baseline claim that the Ollama ARM64 build does CPU inference on this GPU is wrong. Its `cuda_v13` bundle carries `sm_121a` kernels and startup detects the GB10. The CPU fallback is the device probe failing because the resident vLLM model leaves no memory for a second CUDA context, and the same out-of-memory failure reproduces in PyTorch. Ollama's GPU path is capable and unproven here; the confirming test is written down. | [amms010.md](amms010.md) §Ollama on this machine |
| The first phase is deliberately narrower: one medium model trained for HOL specification and proof from the ProofPower build and the SPaDE specifications. The complex scheduling arrangements follow once that capability is established, and are grounded in the measurements that phase records. | [ampl010.md](ampl010.md) |

Two observations corrected the conversation's planning during this session. The memory budget it assumed for serving a large model plus KV cache is understated on this machine: the resident model occupies about 102 GiB of 121 GiB, measured. And its premise of three co-resident tiers does not fit that machine; the surviving part of the idea is the L1/L2 pairing above.

Not settled here, and deferred into the phase: cold load time per checkpoint, the throughput cost of enabling adapters, peak memory of the L1/L2 pairing, and the task-file format that lets a task declare the level it needs.

---

Document ID: amcl004
Author: Grok Build (Grok 4.7)
Status: Complete
