# First phase tuning: one medium model, trained for HOL specification and proof

This narrows the tuning programme in [ampl008.md](ampl008.md) to a single deliverable, and holds the scheduling machinery in [ampl009.md](ampl009.md) at its present level until the deliverable exists. The phase is complete when a medium-sized model, trained on the ProofPower build and the SPaDE specifications, writes HOL that ProofPower accepts, at a measured rate above the same model untrained.

## Why this phase comes first

Two of the project's open questions are answered by the same experiment and by nothing else: how far a locally trained model assists with ProofPower HOL, and whether the training apparatus on this machine works at all. Everything the wider programme needs — adapter registry, gating, promotion, rollback — is exercised once, by one model, on one task class. The scheduling and occupancy questions are then settled against measurements rather than guesses, which is why the level table in [ampl009.md](ampl009.md) §Occupancy is provisional until this phase reports.

## Scope

In:

- one base model, medium-sized, chosen from measured baselines per ampl008 Phase 0;
- the ProofPower build at `$PPDIR` as corpus: the `hol` literate sources for the specification notation and ProofPower HOL interactive proof, `zed` and `daz` for additional proof, and `spc001.pp`–`spc005.pp` as metatheory reference;
- the SPaDE specifications in this repository as the target dialect, with whole theories held out;- the `pp-step` session ([amcd005.py](amcd005.py)) as checker and as the source of step trajectories;
- one LoRA adapter, promoted or rejected by the held-out suite;
- the serving path, so the trained adapter answers requests on the endpoint.

Out, for a later phase:

- more than one specialist, and any adapter family beyond this one;
- policy and value training, MCTS, and the exploration loop;
- an MCP adapter, per [ampl007.md](ampl007.md);
- multi-adapter serving, which is its own experiment;
- workload-driven model switching, which needs the timings below.

## Sequence

1. **Inventory** (ampl008 Phase 1). A versioned manifest of the ProofPower checkout used, source retained unchanged, derived datasets kept separate.
2. **Extract** the corpus into logic-level records, with tactic traces in a separate layer. This is the layering that lets the data survive the move to SPaDE, and it extends the provenance record that ampl008 Phase 3 requires.
3. **Index** the theories, definitions and theorems with their dependencies, so retrieval and the held-out splits can both be computed from it.
4. **Freeze a baseline.** Run the [ampl006.md](ampl006.md) write and repair tasks, plus faulted variants, against candidate models with retrieval and fixed prompts. Record acceptance rate, step acceptance, repair rate, and cost. The untrained baseline is the number the adapter must beat.
5. **Train** one small LoRA. Datasets and outputs outside the worktree, in the places named in [amms010.md](amms010.md).
6. **Gate** on the held-out theories, with a regression pass on general coding and maths prompts. Keep every adapter version.
7. **Serve** the promoted adapter and measure two things the schedule needs: the cost of enabling adapters on the served base, and the wall-clock time of a cold model load on the images actually in use.

Step 4 is the gate on the whole phase. If a prompted baseline is already adequate for the specification work, that is the result, and the phase delivers the evidence rather than an adapter.

## What must be measured, whatever else succeeds

| Measurement | Feeds |
| --- | --- |
| ProofPower acceptance rate of the baseline on held-out theories | The early-exit decision, and ampl008 Phase 2 |
| The same rate with the adapter, against the baseline row | The promotion decision, and ampl008 Phase 4 — only when a training run was commissioned |
| General coding and maths regression | Forgetting, as a drop on work the base already did |
| Cold load time per checkpoint, engine startup included | The switch policy in [ampl009.md](ampl009.md) |
| Throughput cost of `--enable-lora` on the served base | Whether promotion hot-swaps or reloads |
| Peak memory of a medium model beside a small one | Whether the L1/L2 pairing is real |

## When the phase ends

It ends when the capability is established or refuted with a recorded experiment, whichever way the evidence goes. The complex scheduling arrangements then become a proposal grounded in these numbers.

---

Document ID: ampl010
Author: Grok Build (Grok 4.7)
Status: Proposal
Chat log: [amcl004.md](amcl004.md)
