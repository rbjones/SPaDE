# T-expression Proof Context Tests

These tests check the shared constructor rules and recursion automation in both T-expression proof contexts.

```sml
open_theory "T_ex";

fun check_T_ex_context name =
    let
        val _ = set_pc name;
        val _ = tac_proof (([], ⌜∀t:T_ex⦁ mk_T_ex (dest_T_ex t) = t⌝),
            rewrite_tac []);
        val _ = tac_proof (([], ⌜∀p q:BS × T_ex LIST⦁
            mk_T_ex p = mk_T_ex q ⇔ p = q⌝), rewrite_tac []);
        val _ = tac_proof
            (([⌜mk_T_ex (bs, ts) = mk_T_ex (bs', ts')⌝],
              ⌜(bs:BS) = bs' ∧ (ts:T_ex LIST) = ts'⌝),
             GET_NTH_ASM_T 1 strip_asm_tac THEN asm_rewrite_tac []);
        val _ = tac_proof
            (([⌜(bs:BS) = bs'⌝, ⌜(ts:T_ex LIST) = ts'⌝],
              ⌜mk_T_ex (bs, ts) = mk_T_ex (bs', ts')⌝),
             strip_tac THEN asm_rewrite_tac []);
        val _ = basic_prove_∃_rule ⌜∃ f:T_ex → ℕ⦁ ∀bs ts⦁
            f (mk_T_ex (bs, ts)) =
                (step:BS → T_ex LIST → ℕ LIST → ℕ) bs ts (Map f ts)⌝;
        val _ = basic_prove_∃_rule ⌜∃ f:T_ex → ℕ⦁
            (∀bs⦁ f (mk_T_ex (bs, [])) = (base:BS → ℕ) bs) ∧
            (∀bs tx txs⦁ f (mk_T_ex (bs, Cons tx txs)) =
                (step:BS → T_ex → T_ex LIST → ℕ → ℕ LIST → ℕ)
                    bs tx txs (f tx) (Map f txs))⌝;
    in
        ()
    end;

check_T_ex_context "T_ex";
check_T_ex_context "T_ex1";
set_pc "SPaDEroot";
```
