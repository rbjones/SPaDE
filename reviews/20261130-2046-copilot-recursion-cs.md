# Research: T-expression recursion and HOLCONST consistency

## Finding

ProofPower can use additional primitive-recursion or pattern-matching theorems when its automatic existence prover checks a `HOLCONST`. These theorems are not registered with `set_cs_∃_convs`: they are registered in the current proof context with `add_∃_cd_thms` (or `set_∃_cd_thms`, which replaces the existing list).

The path is:

1. `const_spec` invokes the current context's constant-specification existence conversion before falling back to `ConstSpec` (`pp/src/hol/imp046.sml:129-146`).
2. The standard `basic_prove_∃_conv` is installed as such a conversion (`pp/src/hol/imp076.sml:37-40`). Its recursive-definition branch searches the current context's evaluated clausal-definition theorems (`pp/src/hol/imp058.pp:1779-1782, 1892-1897, 2011-2015`).
3. `set_∃_cd_thms` stores theorem entries; `add_∃_cd_thms` unions them with the current context's entries. The evaluator accepts a theorem of the form `∀ step-functions. ∃ f. (∀ clause-variables. f data-construction = step-function recursive-arguments) ∧ ...`; unique existence is supported but not required (`pp/src/hol/dtd051.pp:932-951`, `pp/src/hol/dtd058.pp:455-477`). The standard list recursion theorem is registered this way in the `'list` context (`pp/src/hol/imp076.sml:178`).

## Required T-ex theorem

`T_ex_induction_thm` is now proved in `docs/tlcd004.md`, but a recursion theorem is still needed before the automatic prover can recognize recursive specifications over `mk_T_ex`. The existing `T_ex_prim_rec_thm` at `docs/tlcd004.md:759-762` is only a conjecture, and its universal quantifiers bind both equations from outside their conjunction. ProofPower's evaluator first splits the conjunction and then expects each resulting clause to start with its own universal quantifiers and have the form `f data = step-function ...`; the current statement therefore is not in the accepted form. It also quantifies an unused `bss`.

The most general constructor-recursion theorem to prove is:

```text
∀ (step:BS → 'a LIST → 'a) ⦁
    ∃⋎1 (f:T_ex → 'a) ⦁
        ∀ (bs:BS) (ts:T_ex LIST) ⦁
            f (mk_T_ex (bs, ts)) = step bs (Map f ts)
```

This is the single-constructor recursor: the step function receives the byte-sequence label and the results of recursively processing the child list. If the intended specifications instead use separate empty-list and nonempty-list equations, prove a pattern-matching variant with the quantifiers inside each conjunct:

```text
∀ (base:BS → 'a) (step:BS → 'a LIST → 'a) ⦁
    ∃⋎1 (f:T_ex → 'a) ⦁
        (∀ (bs:BS) ⦁
            f (mk_T_ex (bs, [])) = base bs)
      ∧ (∀ (bs:BS) (tx:T_ex) (txs:T_ex LIST) ⦁
            f (mk_T_ex (bs, Cons tx txs)) =
                step bs (Map f (Cons tx txs)))
```

The theorem or theorems should be proved without assumptions and saved before any recursive `HOLCONST` that is meant to use them. The existing `T_ex_rep_prim_rec_thm` at `docs/tlcd004.md:467-470` is not a suitable substitute for the abstract recursor: it describes a function on all `BS`, with equations only for constructed representations. Its unique-existence claim cannot constrain the function on byte sequences outside the constructor's range. If it is retained as a proof aid, its domain/uniqueness claim must be repaired or restricted to valid representations.

## Registering and using the theorem

`SPaDEroot` is committed in `docs/tlcd002.md:99-104`, so it cannot be amended after `T_ex_prim_rec_thm` is proved. In `tlcd004.md`, create and commit a derived proof context that merges `SPaDEroot` and adds the proved theorem, for example:

```sml
new_pc "T_ex_rec";
merge_pcs ["SPaDEroot"] "T_ex_rec";
add_∃_cd_thms [T_ex_prim_rec_thm] "T_ex_rec";
commit_pc "T_ex_rec";
set_pc "T_ex_rec";
```

Use `add_∃_cd_thms` so the inherited natural-number and list recursion theorems are retained. Recursive `HOLCONST` declarations must be processed with this derived context active; later theories that need automatic recursion proofs must select or merge it too. A small recursive `HOLCONST` smoke test should verify that the chosen theorem form matches the intended clause style before relying on it for further definitions.

## Instruction suggestions

No contributor- or Copilot-specific instruction change is needed; the useful endpoint is to document the T-expression recursion theorem and derived proof-context setup in `tlcd004.md` when they are implemented.
