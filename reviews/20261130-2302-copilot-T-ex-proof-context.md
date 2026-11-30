# Review: T-expression proof-context fields

## Conclusion

The strongest addition is a constructor-equality theorem in the theorem-stripping and conclusion-stripping fields of `'T_ex`. The existing context already supplies rewrite rules and both recursion patterns ([tlcd004.md](../docs/tlcd004.md#proof-contexts)). Other additions below are possible, but the variable-structure entry has not yet demonstrated a benefit over the current recursion-enabled context.

This review uses section 8.8 of the ProofPower HOL Reference Manual: `pp/src/hol/usr029.pp` includes the proof-context interface in `pp/src/hol/dtd051.pp`. The latter describes `st_eqn_cxt`, `sc_eqn_cxt`, `rw_eqn_cxt`, `∃_cd_thms`, `∃_vs_thms`, and the other fields. The standard pair and list contexts use equality rules in both stripping fields (`pp/src/hol/imp076.sml:85-105, 163-178`).

## Constructor equality and stripping

Prove and save the following, where `p` and `q` have type `BS × T_ex LIST`:

```text
∀p q⦁ mk_T_ex p = mk_T_ex q ⇔ p = q
```

The forward direction follows by applying `dest_T_ex` to the equality and using `dest_mk_T_ex_thm`; the reverse is congruence. Add the proved theorem to both `st_eqn_cxt` and `sc_eqn_cxt` with `add_st_thms` and `add_sc_thms` before committing `'T_ex`. The inherited pair context can then further decompose equality between explicit pairs. This is analogous to the standard list and pair contexts, and makes constructor equalities available when stripping assumptions and goal conclusions.

An isolated ProofPower test proved the theorem and registered it. Stripping an assumption `mk_T_ex (bs, ts) = mk_T_ex (bs', ts')` then supplied the component equalities; stripping a matching goal reduced it to pair equality. The corresponding assumption-stripping proof failed in the baseline context. The tests used a copy of `spade.polydb`, not the live database.

## Additional rewrite rules

Induction proves the other inverse:

```text
∀t:T_ex⦁ mk_T_ex (dest_T_ex t) = t
```

This is a natural contracting rewrite rule, complementary to the existing `dest_mk_T_ex_thm`. The constructor-equality theorem above is also a candidate for `add_rw_thms`. Both worked in the isolated test. These are additions to an already populated field, rather than new fields.

An extensional variant could also transform `mk_T_ex p = t` or `t = mk_T_ex p` into equations involving `dest_T_ex t`, analogous to ProofPower's `'pair1` context. Such rules expose destructors on arbitrary terms, so their effect on proof size and interaction with rewriting should be assessed before adding them to `T_ex1`.

## Variable structures for the existence prover

The `∃_vs_thms` field supports pulling universals through existentially quantified functions applied to recognised single-constructor variable structures. Since `mk_T_ex` takes **one pair argument**, the relevant projection list is `[⌜dest_T_ex⌝]`, not separate first- and second-component projections. The entry's theorem can combine the existing `dest_mk_T_ex_thm` with the newly proved inverse above:

```sml
set_∃_vs_thms
    [("mk_T_ex", ([⌜dest_T_ex⌝], vs_thm))] "'T_ex";
```

Here `vs_thm` asserts both `∀p. dest_T_ex (mk_T_ex p) = p` and `∀t. mk_T_ex (dest_T_ex t) = t`. The existing pair entry handles the pair nested inside the constructor argument.

In isolation, this entry enabled `basic_prove_∃_rule` to prove `∃f:T_ex → BS. ∀bs ts. f (mk_T_ex (bs, ts)) = bs` when the recursion entries were deliberately removed; the same test without the entry failed. The pair entry remained present after merging. However, the **current** `T_ex` context already proves this example via its recursion material. With the new entry and both recursion theorems present, representative general and split recursive existence goals still succeeded. These tests establish compatibility for those examples, not a practical improvement for the current context; find a representative additional case before making the entry a default.

The manual says `set_∃_vs_thms` overwrites the field (`dtd051.pp:973-1004`), whereas the installed implementation unions the supplied entries with the field (`imp051.sml:915-946`); merging also unions these entries (`imp051.sml:1145-1167`). Do not rely on the discrepancy without checking the installed version and the resulting merged field. Preserve the inherited pair entry.

## Other fields

The induction theorem and its tactics are already available explicitly; section 8.8 provides no dedicated induction-tactic registration field. The `cs_∃_convs` field already invokes the generic existence machinery, so no additional T-expression-specific conversion is justified by these tests. The proof tactic, proof conversion, matching-modus-ponens and equation-matcher fields are whole procedures, not collections of T-expression theorems; replacing them would risk losing inherited behaviour. No new canonicalisation or discrimination-net entry is indicated by the present material.

## Instruction suggestions

No general contributor instruction change is needed.

### Copilot-specific instructions

No change is needed.
