# Review of the T-expressions specification

Reviewed `docs/tlcd004.md`, focusing on the specifications of `mk_T_ex` and `dest_T_ex`, their consistency proof, and the adjacent induction statement.

## Findings

The abstract specification is coherent. `dest_T_ex (mk_T_ex args) = args` fixes the destructor on constructed terms and makes the constructor injective. The constructor induction conjunct rules out junk; together with the round-trip property, it implies every `T_ex` has a constructor decomposition. The abstract specification does not depend on the byte representation.

The consistency witnesses are:

```text
mk_T_ex (bs, ts) =
  abs_T_ex (mk_T_ex_rep (bs, Map rep_T_ex ts))

dest_T_ex t =
  (Fst (dest_T_ex_rep (rep_T_ex t)),
   Map abs_T_ex (Snd (dest_T_ex_rep (rep_T_ex t))))
```

The induction proof uses representation induction with the strengthened predicate `is_T_ex_rep r ∧ P (abs_T_ex r)`. This incorporates representation validity into the induction hypothesis, so a separate child-inversion lemma is not needed. A list inverse lemma relates valid child representations to `Map rep_T_ex (Map abs_T_ex bl)`, and a map-membership lemma transfers the predicate to the abstracted children. The representation/abstraction inverse then transfers the result back to each abstract term.

The incomplete consistency proof, invalid SML `%` comment, misleading explanation about nonconstructible arguments, and later `xs`/`exs` mismatch have been corrected. The later induction theorem now matches and is derived from the induction conjunct of the saved specification.

The complete extracted `tlcd004.md` loaded successfully in a fresh isolated ProofPower database, with `tlcd002.md` loaded as its prerequisite. The consistency existence theorem and the later induction theorem were both saved; the remaining unproved conjectures are the existing recursion conjectures.
