# === The theory ordinals ===
```th
--- Parents ---

                U_orders        SPaDEroot

--- Children ---

                O

--- Constants ---

$≤⋎s            'a ℙ → 'b ℙ → BOOL
$<⋎s            'a ℙ → 'b ℙ → BOOL
$<⋎o            'a → 'a → BOOL
⋂⋎o             'a ℙ → 'a
$≤⋎o            'a → 'a → BOOL
X⋎o             'a → 'a ℙ
0⋎o             'a
Ub⋎o            'a ℙ → 'a ℙ
SUb⋎o           'a ℙ → 'a ℙ
Sup⋎o           'a ℙ → 'a
Succ⋎o          'a → 'a
Successor⋎o     'a → BOOL
Limit⋎o         'a → BOOL
ω⋎o             'a
Cofinal⋎o       ('a → 'a) → 'a → 'a → BOOL
Cf⋎o            'a → 'a
Regular⋎o       'a → BOOL
StrongLimit⋎o   'a → BOOL
Inaccessible⋎o  'a → BOOL
$◁⋎o            'a → ('a → 'b) → 'a → 'b

--- Fixity ---

Right Infix 300:
                <⋎o     <⋎s     ≤⋎o     ≤⋎s
Right Infix 400:
                ◁⋎o

--- Definitions ---

≤⋎s             ⊢ ∀ A B
                  ⦁ A ≤⋎s B
                      ⇔ (∃ f
                      ⦁ ∀ x y
                        ⦁ x ∈ A ∧ y ∈ A
                            ⇒ f x ∈ B ∧ f y ∈ B ∧ (f x = f y ⇒ x = y))
<⋎s             ⊢ ∀ A B⦁ A <⋎s B ⇔ A ≤⋎s B ∧ ¬ B ≤⋎s A
<⋎o             ⊢ UInitialStrictWellOrdering $<⋎o
⋂⋎o             ⊢ ∀ s⦁ ⋂⋎o s = Minr (Universe, $<⋎o) s
≤⋎o             ⊢ ∀ x y⦁ x ≤⋎o y ⇔ x <⋎o y ∨ x = y
X⋎o             ⊢ ∀ x⦁ X⋎o x = {y|y <⋎o x}
0⋎o             ⊢ 0⋎o = ⋂⋎o {x|T}
Ub⋎o            ⊢ ∀ so⦁ Ub⋎o so = {β|∀ η⦁ η ∈ so ⇒ η ≤⋎o β}
SUb⋎o           ⊢ ∀ so⦁ SUb⋎o so = {β|∀ η⦁ η ∈ so ⇒ η <⋎o β}
Sup⋎o           ⊢ ∀ so⦁ Sup⋎o so = ⋂⋎o (Ub⋎o so)
Succ⋎o          ⊢ ∀ β⦁ Succ⋎o β = ⋂⋎o {γ|β <⋎o γ}
Successor⋎o     ⊢ ∀ β⦁ Successor⋎o β ⇔ (∃ γ⦁ γ <⋎o β ∧ β = Succ⋎o γ)
Limit⋎o         ⊢ ∀ β⦁ Limit⋎o β ⇔ 0⋎o <⋎o β ∧ ¬ Successor⋎o β
ω⋎o             ⊢ ω⋎o = ⋂⋎o {β|Limit⋎o β}
Cofinal⋎o       ⊢ ∀ f γ β
                  ⦁ Cofinal⋎o f γ β
                      ⇔ (∀ ν⦁ ν <⋎o γ ⇒ f ν <⋎o β)
                        ∧ (∀ ρ⦁ ρ <⋎o β ⇒ (∃ ν⦁ ν <⋎o γ ∧ ρ ≤⋎o f ν))
Cf⋎o            ⊢ ∀ β⦁ Cf⋎o β = ⋂⋎o {γ|∃ f⦁ Cofinal⋎o f γ β}
Regular⋎o       ⊢ ∀ β⦁ Regular⋎o β ⇔ Cf⋎o β = β
StrongLimit⋎o   ⊢ ∀ β⦁ StrongLimit⋎o β ⇔ (∀ γ⦁ γ <⋎o β ⇒ ℙ (X⋎o γ) <⋎s X⋎o β)
Inaccessible⋎o  ⊢ ∀ β
                  ⦁ Inaccessible⋎o β
                      ⇔ Regular⋎o β
                        ∧ StrongLimit⋎o β
                        ∧ (∃ η⦁ η <⋎o β ∧ Limit⋎o η)
◁⋎o             ⊢ ∀ x f⦁ x ◁⋎o f = (x, $<⋎o) ⟨◁ f

--- Theorems ---

≤s_refl         ⊢ ∀ A⦁ A ≤⋎s A
subset_≤s_thm   ⊢ ∀ A B⦁ A ⊆ B ⇒ A ≤⋎s B
≤s_trans        ⊢ ∀ A B C⦁ A ≤⋎s B ∧ B ≤⋎s C ⇒ A ≤⋎s C
lt_o_clauses    ⊢ (∀ x⦁ ¬ x <⋎o x)
                    ∧ (((∀ x y⦁ ¬ x = y ⇒ ¬ (x <⋎o y ∧ y <⋎o x))
                        ∧ (∀ x y z⦁ x <⋎o y ∧ y <⋎o z ⇒ x <⋎o z))
                      ∧ (∀ x y⦁ ¬ x = y ⇒ x <⋎o y ∨ y <⋎o x))
                    ∧ (∀ A
                    ⦁ ¬ A = {}
                        ⇒ Minr (Universe, $<⋎o) A ∈ A
                          ∧ (∀ y
                          ⦁ y ∈ A
                              ⇒ y = Minr (Universe, $<⋎o) A
                                ∨ Minr (Universe, $<⋎o) A <⋎o y))
lt_o_uwf        ⊢ UWellFounded $<⋎o
lt_o_wf         ⊢ WellFounded (Universe, $<⋎o)
lt_o_induction_thm
                ⊢ ∀ p⦁ (∀ x⦁ (∀ y⦁ y <⋎o x ⇒ p y) ⇒ p x) ⇒ (∀ x⦁ p x)
ord_rec_thm     ⊢ ∀ af⦁ ∃ f⦁ ∀ x⦁ f x = af ((x, $<⋎o) ⟨◁ f) x
ord_rec_thm2    ⊢ ∀ af⦁ ∃ f⦁ ∀ x⦁ f x = af (x ◁⋎o f) x
ord_rec_thm3    ⊢ ∀ af⦁ ∃ f⦁ ∀ x⦁ f (CombI x) = af (x ◁⋎o f) x
```