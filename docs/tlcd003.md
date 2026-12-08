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

val ORDINAL_INDUCTION_T = GEN_INDUCTION_T lt_o_induction_thm;
val ordinal_induction_tac = gen_induction_tac lt_o_induction_thm;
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
│ Sup⋎o : 'a ℙ → 'a
├───────────
│ ∀ so⦁ Sup⋎o so = ⋂⋎o (Ub⋎o so)
■

ⓈHOLCONST
│ SUb⋎o: 'a ℙ → 'a ℙ
├───────────
│ ∀so⦁ SUb⋎o so = {β | ∀η⦁ η ∈ so ⇒ η <⋎o β}
■

ⓈHOLCONST
│ SSup⋎o : 'a ℙ → 'a
├───────────
│ ∀ so⦁ SSup⋎o so = ⋂⋎o (SUb⋎o so)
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
```

### Ordinal recursion

The generic well-founded recursion theorem is specialized to the ordinal
ordering. The restriction operator exposes only values at smaller ordinals,
and the dummy constructor argument gives the existence theorem the shape
required by the automatic consistency prover.

```sml
declare_infix (400, "◁⋎o");

ⓈHOLCONST
│ $⦏◁⋎o⦎ : 'a → ('a → 'b) → ('a → 'b)
├───────────
│ ∀x f⦁ x ◁⋎o f = (x, $<⋎o) ⟨◁ f
■
```

We now obtain a recursion theorem by specialising the generic well-founded recursion theorem tf_rec_thm2 from the theory ordered_sets (in retro/np/t009.pp) to the ordinal ordering.

```sml
val ord_rec_thm = save_thm ("ord_rec_thm",
	rewrite_rule [lt_o_wf]
		(∀_elim ⌜$<⋎o: 'a → 'a → BOOL⌝ tf_rec_thm2));

val ◁⋎o_def = get_spec ⌜$◁⋎o⌝;

set_goal([], ⌜∀ af⦁ ∃ f:'a → 'a⦁ ∀x⦁ f x = af (x ◁⋎o f) x⌝);
a (rewrite_tac [◁⋎o_def, ord_rec_thm]);
val ord_rec_thm2 = save_pop_thm "ord_rec_thm2";

set_goal([], ⌜∀ af⦁ ∃ f:'a → 'a⦁
	∀x⦁ f (CombI x) = af (x ◁⋎o f) x⌝);
a (strip_tac);
a (strip_asm_tac (∀_elim ⌜af⌝ ord_rec_thm2));
a (∃_tac ⌜f⌝ THEN asm_rewrite_tac [get_spec ⌜CombI⌝]);
val ord_rec_thm3 = save_pop_thm "ord_rec_thm3";
```

ord_rec_thm3 is suitable for defining recursive functions on ordinals, as it captures the well-founded recursion principle specialized to the ordinal ordering in a manner compatible with the automatic consistency prover.

Though recursive definitions can now be formulated over the default well-ordering of any type, because not all types are large enough, it will not be possible to obtained properties which depend on closure properties of the underlying type construed as ordinals.
For this we must chose types which are large enough.
The next theory will introduce types which are very large through a new type constructor `O`.

```sml
add_rw_thms [] "'ordinals";
add_st_thms [] "'ordinals";
add_sc_thms [] "'ordinals";
add_∃_cd_thms [ord_rec_thm3] "'ordinals";
commit_pc "'ordinals";

force_new_pc "ordinals";
merge_pcs ["SPaDEroot", "'ordinals"] "ordinals";
commit_pc "ordinals";

force_new_pc "ordinals1";
merge_pcs ["SPaDEroot1", "'ordinals"] "ordinals1";
commit_pc "ordinals1";
```

The ordinal recursion context is installed before subsequent recursive
definitions are processed. It can be extended with additional recursion,
rewriting, stripping, or consistency theorems as those definitions require.

## The Theory "O" - Strong Infinity

The above theory of "ordinals" is general to initial strict well-orderings of any size, and therefore does not suffice for anything which demands any kind of closure property over the ordinals.
For a the general treatment of recursive datatypes (including foundational ontologies) we require strong closure properties, which can only be done by axiomatic extension.

We now introduce a *polymorphic* strong infinity axiom via a new type constructor `O`.
That it is polymorphic is essential to its use for enumerating polymorphic inductively defined datatypes.

### The type constructor

`O` takes one type argument. `Mk_O` embeds the parameter type into the new type. Its image is some initial segment `X⋎o α`, and it preserves and reflects `$<⋎o`. The parameter type therefore appears as a proper initial segment of the new type, and `α` is a strict upper bound of that copy.
Until this type definition, a new HOL type can only be the same size (or smaller than) some existing type.

The infinity axiom makes ⓣ'a O⌝ much bigger than ⓣO⌝.

The proof context of `ordinals` is committed above so that `O` inherits those definitions.

```sml
new_SPaDE_theory ("O", "ordinals", []);
force_new_pc "'O";
set_pc "ordinals";
```

Though it would be possible to make do with a single axiom to introduce the desired large types, it may be clearer to separate the strong infinity from other convenient features of the large type, such as the embedding of the parameter type.

A type definition will not suffice even for the uncontroversial requirement of the embedding, so we introduce an explicit axiom to capture it.
The following axiom captures the embedding of the parameter type into the new type `O`.

```sml
new_type ("O", 1);
new_const ("Mk_O", ⓣ'a → 'a O⌝);

val Mk_O_axiom = new_axiom (["Mk_O_axiom"], ⌜
	(∃ α:'a O⦁ {β:'a O | ∃ γ:'a⦁ Mk_O γ = β} = X⋎o α)
	∧ (∀ α β:'a⦁ α <⋎o β ⇔ Mk_O α <⋎o Mk_O β)
⌝);
```

### The strong infinity axiom

For every ordinal `β` of the new type there is an inaccessible strictly above `β`, and the range of every function over the predecessors of `β` is strictly bounded by some ordinal `ρ`.

The first clause places an inaccessible above every ordinal. The second is the global replacement clause: the type is regular, and closed under dependent function spaces. `Mk_O` contributes the strict upper bound of the embedded parameter type supplied to the "O" type constructor. The size of the type comes from the inaccessible clause.

```sml
val strong_infinity_axiom = new_axiom (["strong_infinity_axiom"], ⌜
	∀ β:'a O⦁
		(∃ γ:'a O⦁ β <⋎o γ ∧ Inaccessible⋎o γ)
	∧	(∀ f⦁ ∃ ρ:'a O⦁ ∀ ν:'a O⦁ ν <⋎o β ⇒ f ν <⋎o ρ)
⌝);
```

### Proof Context

At this point the is nothing to put into a proof context.
Eventually the closure conditions introduced by the strong infinity axiom will made explicit and there may be materials suitable for a proof context.

## Well Orderings and Enumerations

In this theory we prepare for enumerating recursive datatypes and foundational ontologies with conversions between well-orderings and enumerations, and the concatenation of enumerations.

```sml
new_SPaDE_theory ("enum", "O", []);
force_new_pc "'enum";
set_pc "ordinals";
```

In this theory, an enumeration is a function from any type under the default well-ordering named ⌜$<⋎o⌝ to the type being enumerated which will in general be defined over an initial segment of the ordinals, and hence is given type ⌜'a → 'b OPT⌝, where 'b is the type being enumerated and 'a will usually be of the form ⌜'c O⌝ for some type 'c.

There is a correspondence between enumerations and well-orderings, so we can translate between the two, but this particular theory of enumerations, by requiring enumerations to be over ordinals defined by ⌜$<⋎o⌝ breaks that relationship, because there are many well-orderings which do not correspond to the order imposed by ⌜$<⋎o⌝.

### Ordinal Addition

Addition recurses on its second argument. The predecessors of the first argument supply the zero case.

```sml
declare_infix (400, "+⋎o");

ⓈHOLCONST
│ $+⋎o : 'a O → 'a O → 'a O
├────────────
│ ∀x y⦁ x +⋎o (CombI y) =
│	SSup⋎o {z:'a O | z <⋎o x ∨
│		∃w⦁ w <⋎o y ∧ z = (y ◁⋎o ($+⋎o x)) w}
■
```

### Ordinal Multiplication

Multiplication is the supremum of the products at smaller second arguments, each followed by addition of the first argument.

```sml
declare_infix (410, "*⋎o");

ⓈHOLCONST
│ $*⋎o : 'a O → 'a O → 'a O
├────────────
│ ∀x y⦁ x *⋎o (CombI y) =
│	Sup⋎o {z:'a O | ∃w⦁ w <⋎o y ∧
│		z = (y ◁⋎o ($*⋎o x)) w +⋎o x}
■
```

### Enumerations

We will be using ordinals as representation sets for recursive datatypes.
For this purpose an enumeration of the composite projector which inverts the generators of the datatype is required.
This is equivalent in content to a well-ordering of the domains of the constructors, but having it as an enumeration is essential since the ordinals are the representation type we need to set up the datatype in ProofPower.

The enumeration takes place in rank order, each rank creating a new set of elements which after eliminating duplicates from previous ranks is well-ordered using the axiom of choice and then appended to the enumeration of the previous ranks.

We therefore need to be able to take an enumeration and a set, and append that set to the enumeration.
The default well ordering of the type will do for the new elements.

So we need a function to take a set and produce an enumeration and one to append an enumeration to another.

I think its safe to assume that the ordinals used as the domain of the enumeration will be a large type 'a O, and the type being enumerated some other type 'b.

An enumeration is represented by a function into optional values. Its defined domain must be an initial segment of the ordinals, possibly the whole type, and its values must be distinct.
This represents an empty, partial or total enumeration without requiring a bound beyond the ordinal type.

```sml
declare_type_abbrev ("ENUM", ["'a", "'b"], ⓣ'a O → 'b OPT⌝);

ⓈHOLCONST
│ IsEnumeration : ('a,'b) ENUM → BOOL
├───────────
│ ∀f⦁ IsEnumeration f ⇔
│    (∀i j⦁ i <⋎o j ∧ IsDefined (f j) ⇒ IsDefined (f i))
│  ∧ (∀i j⦁ IsDefined (f i) ∧ IsDefined (f j) ∧ f i = f j ⇒ i = j)
■

ⓈHOLCONST
│ EnumRange : ('a,'b) ENUM → 'b ℙ
├───────────
│ ∀f⦁ EnumRange f = {x | ∃i⦁ f i = Value x}
■
```

`EnumerateSet` selects an enumeration of a set in the default ordering of its elements. It returns `Undefined` if no such enumeration fits in the chosen ordinal type.
The relationship between `'a` and `'b` must be sufficient for the intended sets to fit; the strong infinity axiom does not make an arbitrary `'a O` larger than every `'b`.

```sml
ⓈHOLCONST
│ SetEnumeration : 'b ℙ → ('a,'b) ENUM → BOOL
├───────────
│ ∀s f⦁ SetEnumeration s f ⇔
│    IsEnumeration f ∧ EnumRange f = s ∧
│    (∀i j x y⦁ i <⋎o j ∧ f i = Value x ∧ f j = Value y ⇒ x <⋎o y)
■

ⓈHOLCONST
│ EnumerateSet : 'b ℙ → (('a,'b) ENUM) OPT
├───────────
│ ∀s:'b ℙ⦁ EnumerateSet s =
│    if ∃f:('a,'b) ENUM⦁ SetEnumeration s f
│    then Value (εf:('a,'b) ENUM⦁ SetEnumeration s f)
│    else Undefined
■
```

`AppendEnumeration` retains the first enumeration and appends the values of the second that are not already present, in their original order.
It returns `Undefined` for invalid inputs or when the concatenation cannot be represented in the ordinal type.
Both operations are specified by choice; further existence results are needed to establish when their results are defined.

```sml
ⓈHOLCONST
│ AppendedEnumeration : ('a,'b) ENUM → ('a,'b) ENUM → ('a,'b) ENUM → BOOL
├───────────
│ ∀f g h⦁ AppendedEnumeration f g h ⇔
│    IsEnumeration f ∧ IsEnumeration g ∧ IsEnumeration h ∧
│    EnumRange h = EnumRange f ∪ EnumRange g ∧
│    (∀i⦁ IsDefined (f i) ⇒ h i = f i) ∧
│    (∀i j p q x y⦁ i <⋎o j ∧ g i = Value x ∧ g j = Value y ∧
│        ¬ x ∈ EnumRange f ∧ ¬ y ∈ EnumRange f ∧
│        h p = Value x ∧ h q = Value y ⇒ p <⋎o q)
■

ⓈHOLCONST
│ AppendEnumeration : ('a,'b) ENUM → ('a,'b) ENUM → (('a,'b) ENUM) OPT
├───────────
│ ∀f g:('a,'b) ENUM⦁ AppendEnumeration f g =
│    if ∃h:('a,'b) ENUM⦁ AppendedEnumeration f g h
│    then Value (εh:('a,'b) ENUM⦁ AppendedEnumeration f g h)
│    else Undefined
■
```

The empty set can be enumerated, and appending an enumeration to itself requires no new ordinals.

```sml
set_goal([], ⌜∃f:('a,'b) ENUM⦁ SetEnumeration ({}:'b ℙ) f⌝);
a (∃_tac ⌜λi:'a O⦁ Undefined:'b OPT⌝
    THEN rewrite_tac [get_spec ⌜SetEnumeration⌝, get_spec ⌜IsEnumeration⌝,
        get_spec ⌜EnumRange⌝, get_spec ⌜IsDefined⌝, sets_ext_clauses]);
val empty_set_enumerable_thm = save_pop_thm "empty_set_enumerable_thm";

set_goal([], ⌜∀f:('a,'b) ENUM⦁ IsEnumeration f ⇒ ∃h⦁ AppendedEnumeration f f h⌝);
a (REPEAT strip_tac THEN ∃_tac ⌜f⌝
    THEN asm_rewrite_tac [get_spec ⌜AppendedEnumeration⌝,
        get_spec ⌜EnumRange⌝, sets_ext_clauses]);
a (REPEAT strip_tac);
a (spec_nth_asm_tac 4 ⌜i⌝ THEN asm_rewrite_tac []);
val append_duplicate_enumerable_thm = save_pop_thm "append_duplicate_enumerable_thm";

set_goal([], ⌜IsDefined (EnumerateSet ({}:'b ℙ):(('a,'b) ENUM) OPT)⌝);
a (rewrite_tac [get_spec ⌜EnumerateSet⌝, empty_set_enumerable_thm,
    get_spec ⌜IsDefined⌝]);
val enumerate_empty_thm = save_pop_thm "enumerate_empty_thm";

set_goal([], ⌜∀f:('a,'b) ENUM⦁ IsEnumeration f ⇒ IsDefined (AppendEnumeration f f)⌝);
a (rewrite_tac [get_spec ⌜AppendEnumeration⌝, get_spec ⌜IsDefined⌝]
    THEN REPEAT strip_tac);
a (asm_tac (⇒_elim (∀_elim ⌜f⌝ append_duplicate_enumerable_thm)
    (asm_rule ⌜IsEnumeration f⌝)) THEN asm_rewrite_tac []);
val append_duplicate_thm = save_pop_thm "append_duplicate_thm";
```