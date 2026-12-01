# Strong Infinity

This document specifies two theories.

`ordinals` is a child of `SPaDEroot` and of `U_orders`. It names an initial strict well-ordering of each type and defines the ordinal vocabulary through inaccessibility. The vocabulary leaves open how many ordinals there are.

`O` is a child of `ordinals`. It introduces a type constructor of one argument, embeds the ordinals of the parameter type as an initial segment of the new type, and asserts strong infinity for that type: an inaccessible lies above every ordinal, and every map on a proper initial segment is bounded.

The well-ordering is the one proved in `U_orders`. That parent is pro-tem. The choice operator of HOL is unchanged. `U_orders` supplies `UInitialStrictWellOrdering`, `UWellFounded`, `WellFounded`, and `Minr`.

## The theory `ordinals`

```sml
open SPaDEroot;

new_SPaDE_theory ("ordinals", "SPaDEroot", ["U_orders"]);
force_new_pc "'ordinals";
merge_pcs ["'savedthm_cs_∃_proof"] "'ordinals";
set_pc "SPaDEroot";
```

### Cardinal comparison

`A ≤⋎s B` means there is an injection from `A` into `B`. `A <⋎s B` means that injection exists and there is none from `B` into `A`.

```sml
declare_infix (300, "≤⋎s");
declare_infix (300, "<⋎s");

ⓈHOLCONST
│ $≤⋎s : 'a ℙ → 'b ℙ → BOOL
├──────
│ ∀ A B⦁ A ≤⋎s B ⇔ ∃ f⦁
│	∀ x y⦁ x ∈ A ∧ y ∈ A ⇒ f x ∈ B ∧ f y ∈ B ∧ (f x = f y ⇒ x = y)
■
```

Every set injects into itself, a subset injects into its superset, and the relation is transitive.

```sml
val ≤s_def = get_spec ⌜$≤⋎s⌝;

set_goal ([], ⌜∀ A:'a ℙ⦁ A ≤⋎s A⌝);
a (rewrite_tac [≤s_def] THEN strip_tac
	THEN ∃_tac ⌜λ x:'a⦁ x⌝
	THEN rewrite_tac []);
val ≤s_refl = save_pop_thm "≤s_refl";

set_goal ([], ⌜∀ A B⦁ A ⊆ B ⇒ A ≤⋎s B⌝);
a (rewrite_tac [≤s_def, sets_ext_clauses] THEN REPEAT strip_tac);
a (∃_tac ⌜λ x:'a⦁ x⌝ THEN asm_prove_tac []);
val subset_≤s_thm = save_pop_thm "subset_≤s_thm";

set_goal ([], ⌜∀ A B C⦁ A ≤⋎s B ∧ B ≤⋎s C ⇒ A ≤⋎s C⌝);
a (rewrite_tac [≤s_def] THEN REPEAT strip_tac);
a (∃_tac ⌜λ x⦁ f' (f x)⌝
	THEN asm_rewrite_tac []
	THEN REPEAT strip_tac
	THEN (REPEAT_N 3 (TRY (all_asm_ufc_tac []))));
val ≤s_trans = save_pop_thm "≤s_trans";

ⓈHOLCONST
│ $<⋎s : 'a ℙ → 'b ℙ → BOOL
├──────
│ ∀ A B⦁ A <⋎s B ⇔ A ≤⋎s B ∧ ¬ B ≤⋎s A
■
```

### The ordering

`U_orders` proves that an initial strict well-ordering of the universe exists. That existence theorem is saved and then used to name the ordering `$<⋎o`.

```sml
declare_infix (300, "<⋎o");

val u_initial_strict_well_ordering_thm =
	get_thm "U_orders" "u_initial_strict_well_ordering_thm";

set_goal ([], ⌜∃ $<⋎o:'a → 'a → BOOL⦁ UInitialStrictWellOrdering $<⋎o⌝);
a (strip_asm_tac u_initial_strict_well_ordering_thm);
a (∃_tac ⌜$<<⌝ THEN asm_rewrite_tac []);
save_cs_∃_thm (pop_thm ());

ⓈHOLCONST
│ $<⋎o : 'a → 'a → BOOL
├───────────
│ UInitialStrictWellOrdering $<⋎o
■
```

The clauses, well-foundedness, and induction principle are the corresponding results of `U_orders` instantiated at `$<⋎o`. `lt_o_wf` is well-foundedness of the ordering on the universe.

```sml
val lt_o_def = get_spec ⌜$<⋎o⌝;
val u_iswo_clauses2 = get_thm "U_orders" "u_iswo_clauses2";
val lt_o_clauses = save_thm ("lt_o_clauses",
	⇒_elim (∀_elim ⌜$<⋎o⌝ u_iswo_clauses2) lt_o_def);

val u_iswo_well_founded_thm = get_thm "U_orders" "u_iswo_well_founded_thm";
val lt_o_uwf = save_thm ("lt_o_uwf",
	⇒_elim (∀_elim ⌜$<⋎o⌝ u_iswo_well_founded_thm) lt_o_def);
val lt_o_wf = save_thm ("lt_o_wf",
	rewrite_rule [get_spec ⌜UWellFounded⌝] lt_o_uwf);

val u_iswo_induction_thm = get_thm "U_orders" "u_iswo_induction_thm";
val lt_o_induction_thm = save_thm ("lt_o_induction_thm",
	⇒_elim (∀_elim ⌜$<⋎o⌝ u_iswo_induction_thm) lt_o_def);
```

### Ordinal vocabulary

`⋂⋎o s` is the `$<⋎o`-least element of `s`, named by `Minr` on the universe. `x ≤⋎o y` is the reflexive closure of the strict ordering. `X⋎o x` is the set of predecessors of `x`. `0⋎o` is the least ordinal.

```sml
ⓈHOLCONST
│ ⋂⋎o : 'a ℙ → 'a
├───────────
│ ∀ s⦁ ⋂⋎o s = Minr (Universe, $<⋎o) s
■

declare_infix (300, "≤⋎o");

ⓈHOLCONST
│ $≤⋎o : 'a → 'a → BOOL
├───────────
│ ∀ x y⦁ x ≤⋎o y ⇔ x <⋎o y ∨ x = y
■

ⓈHOLCONST
│ X⋎o : 'a → 'a ℙ
├───────────
│ ∀ x⦁ X⋎o x = {y | y <⋎o x}
■

ⓈHOLCONST
│ 0⋎o : 'a
├───────────
│ 0⋎o = ⋂⋎o {x | T}
■
```

`Ub⋎o so` is the set of upper bounds of `so`. `SUb⋎o so` is the set of strict upper bounds. `Sup⋎o so` is the least upper bound. `Succ⋎o β` is the least ordinal strictly above `β`.

```sml
ⓈHOLCONST
│ Ub⋎o : 'a ℙ → 'a ℙ
├───────────
│ ∀ so⦁ Ub⋎o so = {β | ∀ η⦁ η ∈ so ⇒ η ≤⋎o β}
■

ⓈHOLCONST
│ SUb⋎o : 'a ℙ → 'a ℙ
├───────────
│ ∀ so⦁ SUb⋎o so = {β | ∀ η⦁ η ∈ so ⇒ η <⋎o β}
■

ⓈHOLCONST
│ Sup⋎o : 'a ℙ → 'a
├───────────
│ ∀ so⦁ Sup⋎o so = ⋂⋎o (Ub⋎o so)
■

ⓈHOLCONST
│ Succ⋎o : 'a → 'a
├───────────
│ ∀ β⦁ Succ⋎o β = ⋂⋎o {γ | β <⋎o γ}
■
```

A successor ordinal is the successor of some smaller ordinal. A limit ordinal is a non-zero ordinal which is not a successor. `ω⋎o` is the least limit ordinal.

```sml
ⓈHOLCONST
│ Successor⋎o : 'a → BOOL
├───────────
│ ∀ β⦁ Successor⋎o β ⇔ ∃ γ⦁ γ <⋎o β ∧ β = Succ⋎o γ
■

ⓈHOLCONST
│ Limit⋎o : 'a → BOOL
├───────────
│ ∀ β⦁ Limit⋎o β ⇔ 0⋎o <⋎o β ∧ ¬ Successor⋎o β
■

ⓈHOLCONST
│ ω⋎o : 'a
├───────────
│ ω⋎o = ⋂⋎o {β | Limit⋎o β}
■
```

`Cofinal⋎o f γ β` means that `f` maps the predecessors of `γ` into the predecessors of `β` and that those values are cofinal there. `Cf⋎o β` is the least ordinal which carries such a map. A regular ordinal is equal to its cofinality.

```sml
ⓈHOLCONST
│ Cofinal⋎o : ('a → 'a) → 'a → 'a → BOOL
├───────────
│ ∀ f γ β⦁ Cofinal⋎o f γ β ⇔
│	(∀ ν⦁ ν <⋎o γ ⇒ f ν <⋎o β)
│	∧ (∀ ρ⦁ ρ <⋎o β ⇒ ∃ ν⦁ ν <⋎o γ ∧ ρ ≤⋎o f ν)
■

ⓈHOLCONST
│ Cf⋎o : 'a → 'a
├───────────
│ ∀ β⦁ Cf⋎o β = ⋂⋎o {γ | ∃ f⦁ Cofinal⋎o f γ β}
■

ⓈHOLCONST
│ Regular⋎o : 'a → BOOL
├───────────
│ ∀ β⦁ Regular⋎o β ⇔ Cf⋎o β = β
■
```

A strong limit is closed under power set in the sense of strict cardinal comparison: the power set of each proper initial segment is strictly smaller than the initial segment of the ordinal. An inaccessible ordinal is a regular strong limit with a limit ordinal below it.

```sml
ⓈHOLCONST
│ StrongLimit⋎o : 'a → BOOL
├───────────
│ ∀ β⦁ StrongLimit⋎o β ⇔ ∀ γ⦁ γ <⋎o β ⇒ ℙ (X⋎o γ) <⋎s X⋎o β
■

ⓈHOLCONST
│ Inaccessible⋎o : 'a → BOOL
├───────────
│ ∀ β⦁ Inaccessible⋎o β ⇔
│	Regular⋎o β ∧ StrongLimit⋎o β ∧ ∃ η⦁ η <⋎o β ∧ Limit⋎o η
■

commit_pc "'ordinals";
```

## The type constructor

`O` takes one type argument. `Mk_O` embeds the parameter type into the new type. Its image is some initial segment `X⋎o α`, and it preserves and reflects `$<⋎o`. The parameter type therefore appears as a proper initial segment of the new type, and `α` is a strict upper bound of that copy. Until this axiom, a new HOL type is known only to be non-empty. The embedding is what makes the new type at least as large as its parameter.

The proof context of `ordinals` is committed above so that `O` inherits those definitions.

```sml
new_SPaDE_theory ("O", "ordinals", []);
force_new_pc "'O";
merge_pcs ["'ordinals", "'savedthm_cs_∃_proof"] "'O";
set_pc "SPaDEroot";

new_type ("O", 1);
new_const ("Mk_O", ⓣ'a → 'a O⌝);

val Mk_O_axiom = new_axiom (["Mk_O_axiom"], ⌜
	(∃ α:'a O⦁ {β:'a O | ∃ γ:'a⦁ Mk_O γ = β} = X⋎o α)
	∧ (∀ α β:'a⦁ α <⋎o β ⇔ Mk_O α <⋎o Mk_O β)
⌝);
```

## The axiom

For every ordinal `β` of the new type there is an inaccessible strictly above `β`, and every function on the predecessors of `β` is strictly bounded by some ordinal `ρ`.

The first clause places an inaccessible above every ordinal. The second is the global replacement clause: the type is regular, and closed under dependent function spaces. `Mk_O` contributes the strict upper bound of the embedded parameter. The size of the type comes from the inaccessible clause.

```sml
val strong_infinity_axiom = new_axiom (["strong_infinity_axiom"], ⌜
	∀ β:'a O⦁
		(∃ γ:'a O⦁ β <⋎o γ ∧ Inaccessible⋎o γ)
	∧	(∀ f⦁ ∃ ρ:'a O⦁ ∀ ν:'a O⦁ ν <⋎o β ⇒ f ν <⋎o ρ)
⌝);
```
