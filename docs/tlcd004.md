# The Theory of T-expressions

## Introduction

The purpose of this document is to formally define in ProofPower HOL the theory `T_ex`, a type of T-expressions which will be fundamental to the SPaDE system.
It responds to the requirement raised by task description [tltd004.md](tltd004.md) (to which reference should be made for any details of the task which do not belong here, particlarly refernce to documentation for ProofPower HOL, the language in which the specifications are to be written), providing in the early drafts the more detailed technical description necessary for the formalization of T-expressions in ProofPower HOL.

The task will be complete when the details are fully captured in formal text (HOL in sml) which is processed by ProofPower in the SPaDE build sequence and creates the required T_ex theory, upon which the entire SPaDE architecture rests.

Some proofs are necessary for the introduction of the new type, its associated operations.
Their basic properties, including an induction principle for T-expressions and a recursion principle for recursively defining functions over T-expressions, are to be proven.

T-expressions are a free algebra or inductive datatype.
In order to introduce the type we must choose a representation set and define operators over that set which together provide a structure isomorphic to the desired type T_ex and its primitive operations.
In order to implement T-expressions for SPaDE in Python or to represent them across an MCP interface as JSON, we also need a representation, and it is natural to choose one closely related to the representation set used in the formal definition.

The T_ex type itself is *architectural*, but the manner of concrete representation (for storage or presentation) is not, and may vary across different implementations.
For example, all forms of data storage can be interpreted as SPaDE repositories, given a kr variant designed for that storage idiom.
Though rooted in just one primitive foundational representation, SPaDE is intended to be multilingual by semantic embedding, so that many different concrete syntaxes may be used in presenting the expressions. 

The representation type we choose is that of byte sequences, (which we will denote by the type abbreviation  BS, an abbreviation for the HOL type CHAR LIST, which is really byte LIST), and the set of representatives will be the closure of the empty set of byte sequences under a single T-expressions constructor.

The specification is to be undertaken in the following stages:
1. [Type Aliases](#type-aliases) aligning ProofPower types with SPaDE vocabulary.
2. [Packing and Unpacking](#packing-and-unpacking) of byte sequences.
3. [Representing T-expressions](#representing-t-expressions) as byte sequences, by defining the constructor and destructor over byte sequences, and obtaining the set of representatives as closure of the empty set under the constructor.
4. [The Type T_ex](#the-type-t_ex) Abstracting from the byte sequence representation to an isomorphic structure over the new type T_ex.
5. [Induction and Recursion over T-expressions](#induction-and-recursion-over-t-expressions) Proving that the constructor (mk_T_ex) is OneOne, that the destructor (dest_T_ex) is a left inverse of the constructor and that the type T_ex satisfies the induction principle.

```sml
new_SPaDE_theory ("T_ex", "SPaDEroot", ["wfrel"]);
force_new_pc "'T_ex";
set_pc "SPaDEroot";
```

## Miscellanea

These probably all belong elsewhere, but remain here pro-tem.

### List Processing

The following function takes a list of byte sequences and packs them into an NTBSS.

```sml
ⓈHOLCONST
│   Flatten : 'a LIST LIST → 'a LIST
├──────
│           Flatten [] = []
│ ∧ ∀e l⦁   Flatten (Cons e l) = e @ (Flatten l)
■
```

The following function is intended to make recursive processing of lists more transparent by separating out the recursion involved in processing the list from the functionality being applied to each element.
It takes a state machine and turns it into a function over lists.

```sml
ⓈHOLCONST
│   Iterate1 : ('i OPT × 's → 's × 'o LIST) → ('i LIST × 's) → ('s × 'o LIST)
├──────
│   ∀ (sm:'i OPT × 's → 's × 'o LIST) (ins:'s) (fi: 'i) (il: 'i LIST) ⦁
│       Iterate1 sm ([], ins) = sm (Undefined, ins)
│ ∧     Iterate1 sm ((Cons fi il), ins) =
│            let (ns, nol) = sm (Value fi, ins)
│            in  let (fs, to) = Iterate1 sm (il, ns)
│                in  (fs, nol @ to)
■
```

A property of a function defined by `Iterate1` is proved by induction on the input list. The property may mention the state and the result. On the empty list, `Iterate1` applies the state machine to `Undefined`. In the step, the state machine is applied to `Value` of the head, and the inductive hypothesis is the result of `Iterate1` on the tail, started from the state which that application returns.

```sml
new_conjecture (["Iterate1_induction_thm"], ⌜
    ∀ (sm:'i OPT × 's → 's × 'o LIST)
      (P:'i LIST → 's → 's × 'o LIST → BOOL) ⦁
        (∀ (ins:'s) ⦁ P [] ins (sm (Undefined, ins)))
      ∧ (∀ (fi:'i) (il:'i LIST) (ins:'s) ⦁
            let (ns, nol) = sm (Value fi, ins)
            in  let (fs, to) = Iterate1 sm (il, ns)
                in  P il ns (fs, to)
                    ⇒ P (Cons fi il) ins (fs, nol @ to))
      ⇒ ∀ (il:'i LIST) (ins:'s) ⦁
            P il ins (Iterate1 sm (il, ins))⌝);
```

```sml
set_goal([], ⌜
    ∀ (sm:'i OPT × 's → 's × 'o LIST)
      (P:'i LIST → 's → 's × 'o LIST → BOOL) ⦁
        (∀ (ins:'s) ⦁ P [] ins (sm (Undefined, ins)))
      ∧ (∀ (fi:'i) (il:'i LIST) (ins:'s) ⦁
            let (ns, nol) = sm (Value fi, ins)
            in  let (fs, to) = Iterate1 sm (il, ns)
                in  P il ns (fs, to)
                    ⇒ P (Cons fi il) ins (fs, nol @ to))
      ⇒ ∀ (il:'i LIST) (ins:'s) ⦁
            P il ins (Iterate1 sm (il, ins))⌝);
a (REPEAT ∀_tac THEN strip_tac THEN ∀_tac);
a (list_induction_tac ⌜il⌝);
a (asm_rewrite_tac [get_spec ⌜Iterate1⌝]);
a (REPEAT ∀_tac THEN asm_rewrite_tac [get_spec ⌜Iterate1⌝, let_def]);
a (list_spec_nth_asm_tac 2 [⌜x⌝, ⌜il⌝, ⌜ins⌝]);
a (spec_nth_asm_tac 2 ⌜Fst (sm (Value x, ins))⌝);
a (GET_NTH_ASM_T 2 (ante_tac o rewrite_rule [let_def]) THEN asm_rewrite_tac [pair_clauses]);
val Iterate1_induction_thm = save_pop_thm "Iterate1_induction_thm";
```

## Type Aliases

SPaDE (and the version of ProofPower we are working with) are not tied to single byte representations of characters.
The utf8 branch of ProofPower uses the utf8 encoding for characters, which may occupy more than one byte.
SPaDE is intended to be agnostic as to the represenation of characters, and allows byte sequences for names and data of any format.
This may cause some awkwardness for the JSON representation used in the MCP interface, but these will only affect the presentation of names which are not valid UTF-8 sequences, which are unlikely in the terran diasporan repository.

We therefore prefer to think of the type CHAR as a single byte and STRING as a sequence of bytes.
For concision, we will use the abbreviations B and BS.

In order to represent structured entities in SPaDE, we make use of an algorithm to pack multiple byte sequences into a single byte sequence.
This is done by using the byte named `END` to mark the end of each constituent byte sequence.
Since the sequences might contain `END` bytes themselves, the byte named `ESC` is used to indicate that the following byte should be interpreted literally rather than as a terminator.

When a string is converted to be suitable for concatenation in that way, with an `END` terminator added and escape characters inserted as needed, we call it an NTBS (though this will not be a HOL type).
The name originally stood for null-terminated byte string; `END` is no longer null.
When several such NTBS are concatenated together we may use the acronym NTBSS for the result.
An NTBSS is not an NTBS, but the packing algorithm can be applied to convert it into an NTBS.
NTBS and NTBSS are kinds of byte sequences which are not coextensive with the type BS, but the collection obtained by starting from the empty set and repeating a construction which yields an NTBSS will be used as representation for the type T_ex (short for T-expression) which this document defines. 

Here are the type aliases for B and BS:

```sml
declare_type_abbrev ("B", [], ⌜:CHAR⌝);
declare_type_abbrev ("BS", [], ⌜:CHAR LIST⌝);
```

The packing constants are natural-number values which select the corresponding character values:

```sml
ⓈHOLCONST
│   END : ℕ
├──────
│   END = 255
■
```

```sml
ⓈHOLCONST
│   ESC : ℕ
├──────
│   ESC = 254
■
```

```sml
val end_char_rep_thm = rewrite_rule [get_spec ⌜IsCharRep⌝, less_conv ⌜255 < 256⌝]
    (∀_elim ⌜255⌝ (∧_right_elim (get_spec ⌜AbsChar⌝)));
val esc_char_rep_thm = rewrite_rule [get_spec ⌜IsCharRep⌝, less_conv ⌜254 < 256⌝]
    (∀_elim ⌜254⌝ (∧_right_elim (get_spec ⌜AbsChar⌝)));
set_goal([], ⌜¬ AbsChar END = AbsChar ESC⌝);
a (rewrite_tac [get_spec ⌜END⌝, get_spec ⌜ESC⌝]
    THEN LEMMA_T ⌜RepChar (AbsChar 255) = 255 ∧ RepChar (AbsChar 254) = 254⌝ asm_tac);
a (rewrite_tac [end_char_rep_thm, esc_char_rep_thm]);
a (asm_prove_tac [ℕ_eq_conv ⌜255 = 254⌝]);
a (cases_tac ⌜AbsChar 255 = AbsChar 254⌝ THEN asm_rewrite_tac [ℕ_eq_conv ⌜255 = 254⌝]);
a (GET_NTH_ASM_T 1 (fn th => asm_tac (rewrite_rule [th, esc_char_rep_thm] end_char_rep_thm)));
a (asm_fc_tac [ℕ_eq_conv ⌜254 = 255⌝]);
val END_ESC_distinct_thm = save_pop_thm "END_ESC_distinct_thm";
val ESC_END_distinct_thm = conv_rule (RAND_C eq_sym_conv) END_ESC_distinct_thm;
```

## Packing and Unpacking

We refer to the process of converting BS to terminated byte strings (NTBS) and concatenated terminated byte strings (NTBSS) as packing, and the reverse process as unpacking.
The algorithms for packing and unpacking are as follows.

On packing, every byte `END` is written as the two bytes `ESC END`. A byte `ESC` that precedes `END`, precedes `ESC`, or is the last byte of the input, is written as the two bytes `ESC ESC`. A byte `ESC` that precedes any other byte is copied unchanged. Every other byte is copied. The byte `END` is then written at the end.

On unpacking, bytes are read until an unescaped `END`. An escape that precedes `END` contributes an `END`. An escape that precedes `ESC` contributes an `ESC`. An escape that precedes any other byte contributes both bytes. The terminating `END` is discarded. The bytes after it are the remainder.

The same cases, written as the bytes of the encoded content and then the terminating `END`:

| Input bytes | Encoded bytes, including the terminator |
| --- | --- |
| (empty) | `END` |
| `hello` | `hello` `END` |
| `END` | `ESC END` `END` |
| `ESC` | `ESC ESC` `END` |
| `END ESC` | `ESC END` `ESC ESC` `END` |
| `ESC 2` | `ESC 2` `END` |
| `ESC END` | `ESC ESC` `ESC END` `END` |
| `ESC ESC` | `ESC ESC` `ESC ESC` `END` |
| `a END b ESC c` | `a` `ESC END` `b` `ESC` `c` `END` |

An NTBSS is the concatenation of zero or more NTBS.

To formally define the conversion from BS to NTBS, we introduce the function `mk_NTBS_step` which handles one byte at a time, and `mk_NTBS` which iterates this step over the entire byte sequence.
When its state is true, the step has already emitted an `ESC` for the preceding input byte and must determine whether that `ESC` needs to be escaped.

```sml
ⓈHOLCONST
│   mk_NTBS_step : B OPT × BOOL → BOOL × BS
├──────
│   ∀(bopt:B OPT) (esc:BOOL) ⦁
│        mk_NTBS_step (bopt, esc) =
│           if bopt = Undefined
│           then if esc
│                then (F, [AbsChar ESC; AbsChar END])
│                else (F, [AbsChar END])
│           else if esc
│           then if ValueOf bopt = AbsChar ESC
│                then (T, [AbsChar ESC; AbsChar ESC])
│                else if ValueOf bopt = AbsChar END
│                     then (F, [AbsChar ESC; AbsChar ESC; AbsChar END])
│                     else (F, [ValueOf bopt])
│           else if ValueOf bopt = AbsChar ESC
│                then (T, [AbsChar ESC])
│                else if ValueOf bopt = AbsChar END
│                     then (F, [AbsChar ESC; AbsChar END])
│                     else (F, [ValueOf bopt])
■
```

```sml
ⓈHOLCONST
│   mk_NTBS : BS → BS
├──────
│   ∀bs⦁ mk_NTBS bs = Snd(Iterate1 mk_NTBS_step (bs, F))
■
```

The following theorems check the terminator and escape cases in the encoding table, including an escape before an ordinary byte.

```sml
set_goal([], ⌜
    mk_NTBS [] = [AbsChar END]
  ∧ mk_NTBS [AbsChar END] = [AbsChar ESC; AbsChar END; AbsChar END]
  ∧ mk_NTBS [AbsChar ESC] = [AbsChar ESC; AbsChar ESC; AbsChar END]
  ∧ mk_NTBS [AbsChar ESC; AbsChar END] =
        [AbsChar ESC; AbsChar ESC; AbsChar ESC; AbsChar END; AbsChar END]
  ∧ mk_NTBS [AbsChar ESC; AbsChar ESC] =
        [AbsChar ESC; AbsChar ESC; AbsChar ESC; AbsChar ESC; AbsChar END]⌝);
a (rewrite_tac (map get_spec [⌜mk_NTBS⌝, ⌜Iterate1⌝, ⌜mk_NTBS_step⌝,
    ⌜$@:BS → BS → BS⌝] @ [let_def, END_ESC_distinct_thm, ESC_END_distinct_thm]));
val mk_NTBS_examples_thm = save_pop_thm "mk_NTBS_examples_thm";
```

```sml
set_goal([], ⌜∀x:B ⦁ ¬ x = AbsChar ESC ∧ ¬ x = AbsChar END
    ⇒ mk_NTBS [AbsChar ESC; x] = [AbsChar ESC; x; AbsChar END]⌝);
a (REPEAT strip_tac THEN asm_rewrite_tac (map get_spec
    [⌜mk_NTBS⌝, ⌜Iterate1⌝, ⌜mk_NTBS_step⌝, ⌜$@:BS → BS → BS⌝]
    @ [let_def, END_ESC_distinct_thm, ESC_END_distinct_thm]));
val mk_NTBS_escape_ordinary_thm = save_pop_thm "mk_NTBS_escape_ordinary_thm";
```

The following function packs a list of byte sequences into a single byte sequence by first converting each to terminated form and then concatenating them.
This is what we are calling an NTBSS.
It is not an NTBS (unless the list contains exactly one byte sequence).

```sml
ⓈHOLCONST
│   mk_NTBSS : BS LIST → BS
├──────
│       mk_NTBSS = Flatten o (Map mk_NTBS)
■
```

```sml
declare_alias ("B", ⌜mk_NTBS⌝);
```

```sml
new_conjecture (["mk_NTBS_not_empty_thm"],
    ⌜∀(bs:BS)⦁ ¬ mk_NTBS bs = []⌝);
```

```sml
set_goal([], ⌜∀(bs:BS)⦁ ¬ mk_NTBS bs = []⌝);
a (rewrite_tac [get_spec ⌜mk_NTBS⌝] THEN strip_tac);
a (strip_asm_tac (∀_elim ⌜bs⌝ list_cases_thm)
    THEN (asm_rewrite_tac ((map get_spec [⌜Iterate1⌝, ⌜mk_NTBS_step⌝])@[let_def])));
a (cases_tac ⌜x = AbsChar ESC⌝ THEN asm_rewrite_tac[get_spec ⌜$@:BS LIST → BS LIST → BS LIST⌝]);
a (cases_tac ⌜x = AbsChar END⌝ THEN asm_rewrite_tac[get_spec ⌜$@:BS LIST → BS LIST → BS LIST⌝]);
val mk_NTBS_not_empty_thm = save_pop_thm "mk_NTBS_not_empty_thm";
```

```sml
new_conjecture (["OneOne_mk_NTBSS_thm"],
    ⌜OneOne mk_NTBSS⌝);
```

This is proved below using the unpacking function.

Unpacking an NTBSS can be done using the `dest_NTBSS` function, which iteratively applies `dest_NTBSS_step` to extract each NTBS and any residual bytes.

```sml
ⓈHOLCONST
│   dest_NTBSS_step : B OPT × (BOOL × BS) → (BOOL × BS) × BS LIST
├──────
│   ∀(bopt:B OPT) (esc:BOOL) (pbs:BS)⦁
│   dest_NTBSS_step (bopt, (esc, pbs)) =
│   if bopt = Undefined
│   then ((esc, pbs), [])
│   else if esc
│   then    if ValueOf bopt = AbsChar END ∨ ValueOf bopt = AbsChar ESC
│           then ((F, pbs @ [ValueOf bopt]), [])
│           else ((F, pbs @ [AbsChar ESC; ValueOf bopt]), [])
│   else if ValueOf bopt = AbsChar END
│   then ((F, []), [pbs])
│   else if ValueOf bopt = AbsChar ESC
│   then ((T, pbs), [])
│   else ((F, pbs @ [ValueOf bopt]), [])
■
```

In the following unpack specification, which is intended to be applied to a concatenation of NTBS, the first component in the result is any residue which appears after the last NTBS in the byte sequence.
The residue is partly decoded and if it ends with an escape character that character will not be in the residual byte sequence, but will cause the accompanying BOOL to be T.

```sml
ⓈHOLCONST
│   dest_NTBSS : BS → (BOOL × BS) × BS LIST
├──────
│   ∀bs:BS⦁ dest_NTBSS bs = Iterate1 dest_NTBSS_step (bs, (F, []))
■
```

```sml
new_conjecture(["dest_mk_NTBSS_lemma"], ⌜∀bss:BS LIST⦁ dest_NTBSS (mk_NTBSS bss) = ((F, []) , bss)⌝);
```

The inverse proof uses list append laws and a stronger invariant.
In that invariant, a true escape state means the encoder has already emitted an `ESC` which the decoder has yet to resolve.
The remainder after the encoded byte sequence is arbitrary.

```sml
set_goal([], ⌜∀l:'a LIST ⦁ l @ [] = l⌝);
a (∀_tac THEN list_induction_tac ⌜l:'a LIST⌝ THEN asm_rewrite_tac [append_def]);
val ntbs_append_nil_thm = save_pop_thm "ntbs_append_nil_thm";

set_goal([], ⌜∀ (l1:'a LIST) (l2:'a LIST) (l3:'a LIST) ⦁
    (l1 @ l2) @ l3 = l1 @ (l2 @ l3)⌝);
a (REPEAT ∀_tac THEN list_induction_tac ⌜l1:'a LIST⌝ THEN asm_rewrite_tac [append_def]);
val ntbs_append_assoc_thm = save_pop_thm "ntbs_append_assoc_thm";
```

```sml
set_goal([], ⌜∀ (bs:BS) (esc:BOOL) (pbs:BS) (rest:BS) ⦁
    Iterate1 dest_NTBSS_step
        (Snd (Iterate1 mk_NTBS_step (bs, esc)) @ rest, (esc, pbs))
    = (let (state, out) = Iterate1 dest_NTBSS_step (rest, (F, []))
       in (state, Cons ((if esc then pbs @ [AbsChar ESC] else pbs) @ bs) out))⌝);
a (∀_tac THEN list_induction_tac ⌜bs:BS⌝);
a (REPEAT ∀_tac THEN cases_tac ⌜esc:BOOL⌝ THEN asm_rewrite_tac
    (map get_spec [⌜Iterate1⌝, ⌜mk_NTBS_step⌝, ⌜dest_NTBSS_step⌝, ⌜$@:BS → BS → BS⌝]
    @ [let_def, END_ESC_distinct_thm, ntbs_append_nil_thm]));
a (REPEAT ∀_tac THEN cases_tac ⌜esc:BOOL⌝
    THEN cases_tac ⌜x = AbsChar ESC⌝ THEN cases_tac ⌜x = AbsChar END⌝);
a (GET_NTH_ASM_T 2 (fn th => asm_tac (rewrite_rule [th] (asm_rule ⌜x = AbsChar END⌝)))
    THEN GET_NTH_ASM_T 1 (asm_tac o eq_sym_rule) THEN asm_fc_tac [END_ESC_distinct_thm]);
val ntbs_inverse_tac = asm_rewrite_tac
    (map get_spec [⌜Iterate1⌝, ⌜mk_NTBS_step⌝, ⌜dest_NTBSS_step⌝, ⌜$@:BS → BS → BS⌝]
    @ [let_def, pair_clauses, END_ESC_distinct_thm, ESC_END_distinct_thm,
       ntbs_append_nil_thm, ntbs_append_assoc_thm]);
a (ntbs_inverse_tac THEN TRY (rewrite_tac [let_def, pair_clauses]));
a (ntbs_inverse_tac THEN TRY (rewrite_tac [let_def, pair_clauses]));
a (ntbs_inverse_tac THEN TRY (rewrite_tac [let_def, pair_clauses]));
a (GET_NTH_ASM_T 2 (fn th => asm_tac (rewrite_rule [th] (asm_rule ⌜x = AbsChar END⌝)))
    THEN GET_NTH_ASM_T 1 (asm_tac o eq_sym_rule) THEN asm_fc_tac [END_ESC_distinct_thm]);
a (ntbs_inverse_tac THEN TRY (rewrite_tac [let_def, pair_clauses]));
a (ntbs_inverse_tac THEN TRY (rewrite_tac [let_def, pair_clauses]));
a (ntbs_inverse_tac THEN TRY (rewrite_tac [let_def, pair_clauses]));
val NTBS_step_inverse_thm = save_pop_thm "NTBS_step_inverse_thm";
```

```sml
set_goal([], ⌜∀bss:BS LIST⦁ dest_NTBSS (mk_NTBSS bss) = ((F, []), bss)⌝);
a (∀_tac THEN list_induction_tac ⌜bss:BS LIST⌝);
a (rewrite_tac (map get_spec [⌜dest_NTBSS⌝, ⌜dest_NTBSS_step⌝,
    ⌜mk_NTBSS⌝, ⌜Flatten⌝, ⌜Map⌝, ⌜Iterate1⌝]));
a (∀_tac THEN rewrite_tac (map get_spec [⌜dest_NTBSS⌝, ⌜mk_NTBSS⌝,
    ⌜Flatten⌝, ⌜Map⌝, ⌜mk_NTBS⌝] @ [NTBS_step_inverse_thm, let_def, pair_clauses, append_def]));
a (GET_NTH_ASM_T 1 (asm_tac o rewrite_rule [get_spec ⌜dest_NTBSS⌝, get_spec ⌜mk_NTBSS⌝])
    THEN asm_rewrite_tac []);
val dest_mk_NTBSS_lemma = save_pop_thm "dest_mk_NTBSS_lemma";
```

```sml
set_goal([], ⌜OneOne mk_NTBSS⌝);
a (rewrite_tac [get_spec ⌜OneOne⌝] THEN REPEAT strip_tac);
a (GET_NTH_ASM_T 1 (fn th =>
    asm_tac (rewrite_rule [dest_mk_NTBSS_lemma] (app_fun_rule ⌜dest_NTBSS⌝ th)))
    THEN asm_rewrite_tac []);
val OneOne_mk_NTBSS_thm = save_pop_thm "OneOne_mk_NTBSS_thm";
```

## Representing T-expressions

T-expressions will be represented (before type abstraction) as byte strings, but only those byte strings which can be reached by repeated application of the T-expression constructor starting from the empty list of T-expressions.
That they are reachable in this way is essential to the principle of induction without which proving general properties about T-expressions would not be possible.
The construction always yields an NTBSS, and therefore any byte sequence which does not end in an unescaped `END` cannot be the representation of a T-expression.

A T-expression may be thought of as a constructor in an abstract syntax, or more generally as an element in an inductively defined set or free algebra.
The construction takes a single byte sequence which might be the name of the constructor in the abstract syntax, and a finite list of T-expressions which would then represent the constituents of the constructed expression.
The former is simply a byte sequence and the latter is a finite sequence of byte sequences representing T-expressions.
The constructor adds the first argument to the front of the sequence (head of the list), and then converts the whole into an NTBSS.

Only the first argument is an arbitrary byte sequence; the second must be a finite list of T_ex representations.

The types of the constructor and destructor over the representation type might be written as ⓣBS × BS LIST⌝, showing the distinction between the first parameter which is an arbitrary byte sequence and the second which is a finite list of T_ex representations (which are byte sequences, but only those which are reachable by repeated application of the T-expression constructor).

```sml
ⓈHOLCONST
│   mk_T_ex_rep : BS × BS LIST → BS;
│   dest_T_ex_rep : BS → BS × BS LIST
├──────
│   ∀(bs:BS) (bl:BS LIST)⦁
│       mk_T_ex_rep (bs, bl) = mk_NTBSS (Cons bs bl)
│∧      dest_T_ex_rep bs = let (_, bss) = dest_NTBSS (bs) in (Hd bss, Tl bss)
■
```


The second argument is required to be a finite list of T_ex representations. This requirement is captured by the definition of `is_T_ex_rep`, which checks membership in the intersection of all sets closed under the `mk_T_ex_rep` constructor.

We need to prove that a T_ex representation exists, that the set of T_ex representations is non-empty, in order to justify the introduction of the type T_ex.

The extra constraints on the arguments can be stipulated when forming the closure operation which defines the set of T_ex representations.

```sml
ⓈHOLCONST
│   is_T_ex_rep : BS → BOOL
├──────
│   ∀(bs:BS)⦁
│       is_T_ex_rep bs = bs ∈
│        ⋂{S | ∀e el⦁
│                    List2Set el ⊆ S
│                ⇒   mk_T_ex_rep (e, el) ∈ S}
■
```

The closure condition is then that a set of byte sequences is mk-T-ex-rep-closed if, whenever it contains all the elements of a finite list of T_ex representations, it also contains the result of applying mk_T_ex_rep to an arbitrary byte sequence and that list, which is to say applying mk_NTBSS to the concatenation of the byte sequence and the list of T_ex representations.
(All T_ex representations are NTBSS, not NTBS, the mk_T_ex_rep constructor converts each element of the list into NTBS in order to pack them into an NTBSS.)

```sml
set_goal([], ⌜∃s⦁ is_T_ex_rep s⌝);
a (rewrite_tac [get_spec ⌜is_T_ex_rep⌝]);
a (∃_tac ⌜mk_T_ex_rep ([],[])⌝
    THEN rewrite_tac (map get_spec [⌜$⋂⌝, ⌜$⊆⌝, ⌜$∈⋎L⌝, ⌜List2Set⌝])
    THEN REPEAT strip_tac);
a (list_spec_nth_asm_tac 1 [⌜[]:BS⌝,⌜[]:BS LIST⌝]);
val T_ex_rep_non_empty_thm = pop_thm();
```

```sml
set_goal([],⌜∀P:BS → BOOL⦁
        (∀(bs:BS) (bsl:BS LIST)⦁
            (∀e⦁ e ∈⋎L bsl ⇒ P e) ⇒ P (mk_T_ex_rep (bs, bsl)))
        ⇒ ∀(bs:BS)⦁ is_T_ex_rep bs ⇒ P bs⌝);
a (rewrite_tac (map get_spec [⌜is_T_ex_rep⌝, ⌜mk_T_ex_rep⌝]) THEN REPEAT strip_tac);
a (spec_nth_asm_tac 1 ⌜{bs | P bs}⌝);
a (list_spec_nth_asm_tac 4 [⌜e⌝, ⌜el⌝]);
a (swap_asm_concl_tac ⌜List2Set el ⊆ {bs|P bs}⌝);
a (rewrite_tac (map get_spec [⌜$⊆⌝,⌜$∈⋎L⌝,⌜List2Set⌝]));
a (REPEAT strip_tac);
a (∃_tac ⌜e'⌝ THEN REPEAT strip_tac);
val T_ex_rep_induction_thm = save_pop_thm("T_ex_rep_induction_thm");
```

The closure of the empty set under the mk_T_ex_rep constructor yields the set of all T_ex representations.
This set is used to introduce the type T_ex.

## The Type T_ex

To introduce the type T_ex, the theorem that the closure of the empty set under the mk_T_ex_rep constructor is non-empty is required.
This is straightforward as any byte sequence together with an empty list of T_ex representations is in the closure, ensuring non-emptiness.

Once the type is introduced the constructor and destructor over the representation type are transported across the representation bijection to provide witnesses for the consistency of the abstract specification of mk_T_ex and dest_T_ex given below. The transport features only in that consistency proof: neither the specification, nor anything developed from it, mentions the representation.

```sml
val T_ex_type_defn = new_type_defn (["T_ex_type_defn"], "T_ex", [],  T_ex_rep_non_empty_thm);
```

The types of the constructor and destructor are to be as follows:

```sml
val T_ex_type_defn_lemma = save_thm ("T_ex_type_defn_lemma",
    rewrite_rule [T_ex_type_defn] (inst_type_rule [(ⓣT_ex⌝, ⓣ'a⌝)] (∀_elim ⌜is_T_ex_rep⌝ type_defn_lemma4)));
```

```sml
set_goal([], ⌜
    ∃(rep_T_ex : T_ex → BS) (abs_T_ex : BS → T_ex)⦁
    (∀ a⦁ abs_T_ex (rep_T_ex a) = a)
        ∧ (∀ r⦁ is_T_ex_rep r ⇔ rep_T_ex (abs_T_ex r) = r)
        ∧ OneOne rep_T_ex
        ∧ (∀ a⦁ is_T_ex_rep (rep_T_ex a))⌝);
a (strip_asm_tac T_ex_type_defn_lemma);
a (∃_tac ⌜rep⌝ THEN ∃_tac ⌜abs⌝ THEN REPEAT strip_tac
    THEN TRY (asm_rewrite_tac[]));
a (asm_fc_tac[]);
save_cs_∃_thm(pop_thm());
```

```sml
ⓈHOLCONST
│   rep_T_ex : T_ex → BS;
│   abs_T_ex : BS → T_ex
├──────
│   (∀ a⦁ abs_T_ex (rep_T_ex a) = a)
│         ∧ (∀ r⦁ is_T_ex_rep r ⇔ rep_T_ex (abs_T_ex r) = r)
│         ∧ OneOne rep_T_ex
│         ∧ (∀ a⦁ is_T_ex_rep (rep_T_ex a))
■
```

The following specification characterises the constructor and destructor over T_ex abstractly, in the style of the theory LIST in the ProofPower standard library: the destructor recovers the data with which a term was constructed, and the constructor satisfies the induction principle which expresses that every T_expression is denotationally built from data by the construction.
The round trip property determines the destructor on constructed terms, and the induction conjunct rules out elements that are not constructible. Consequently every T_ex has a constructor decomposition, although the specification does not state that decomposition directly as an equation for the destructor.
The witnesses used below establish consistency using the representation functions, but the representation features in no part of the specification itself.

For concision in the presentation of T-expressions the alias `T` is introduced for the constructor `mk_T_ex`, this is effectively overloading the name already used for the BOOLean truth value, but since the latter is not a function, ambiguity is unlikely to arise.

The representation-level constructor has a left inverse, and it preserves the set of T-expression representations when applied to a list of represented T-expressions.
These properties provide the witnesses for the consistency proof of the abstract specification.

```sml
set_goal([], ⌜∀(bs:BS) (bl:BS LIST)⦁
    dest_T_ex_rep (mk_T_ex_rep (bs, bl)) = (bs, bl)⌝);
a (rewrite_tac [get_spec ⌜mk_T_ex_rep⌝, dest_mk_NTBSS_lemma, let_def,
    pair_clauses, get_spec ⌜Hd⌝, get_spec ⌜Tl⌝]);
val dest_mk_T_ex_rep_thm = save_pop_thm "dest_mk_T_ex_rep_thm";
```

```sml
set_goal([], ⌜∀(ts:T_ex LIST) (s:BS SET)⦁
    (∀t⦁ rep_T_ex t ∈ s) ⇒ ∀x⦁ x ∈⋎L Map rep_T_ex ts ⇒ x ∈ s⌝);
a (∀_tac THEN list_induction_tac ⌜ts:T_ex LIST⌝
    THEN asm_rewrite_tac (map get_spec [⌜Map⌝, ⌜$∈⋎L⌝])
    THEN REPEAT strip_tac THEN TRY (asm_fc_tac []));
a (spec_nth_asm_tac 3 ⌜x:T_ex⌝ THEN asm_rewrite_tac []);
a (spec_nth_asm_tac 1 ⌜x':BS⌝ THEN asm_rewrite_tac []);
val rep_map_membership_thm = pop_thm();

set_goal([], ⌜∀(bs:BS) (ts:T_ex LIST)⦁
    is_T_ex_rep (mk_T_ex_rep (bs, Map rep_T_ex ts))⌝);
a (rewrite_tac [get_spec ⌜is_T_ex_rep⌝] THEN REPEAT strip_tac
    THEN list_spec_nth_asm_tac 1 [⌜bs:BS⌝, ⌜Map rep_T_ex ts⌝]
    THEN swap_asm_concl_tac ⌜¬ List2Set (Map rep_T_ex ts) ⊆ s⌝
    THEN rewrite_tac (map get_spec [⌜$⊆⌝, ⌜$∈⋎L⌝, ⌜List2Set⌝]));
a (ante_tac (∀_elim ⌜s:BS SET⌝ (∀_elim ⌜ts:T_ex LIST⌝ rep_map_membership_thm)));
a (strip_tac);
a (swap_asm_concl_tac ⌜¬ rep_T_ex t ∈ s⌝
    THEN asm_tac (∀_elim ⌜t:T_ex⌝
        (∧_right_elim (∧_right_elim (∧_right_elim (get_spec ⌜rep_T_ex⌝))))));
a (GET_NTH_ASM_T 1 (asm_tac o rewrite_rule (map get_spec [⌜is_T_ex_rep⌝, ⌜$⋂⌝]))
    THEN spec_nth_asm_tac 1 ⌜s:BS SET⌝);
a (list_spec_nth_asm_tac 8 [⌜e:BS⌝, ⌜el:BS LIST⌝] THEN asm_rewrite_tac []);
val T_ex_rep_closure_thm = save_pop_thm "T_ex_rep_closure_thm";

set_goal([], ⌜∀ts:T_ex LIST⦁ Map abs_T_ex (Map rep_T_ex ts) = ts⌝);
a (∀_tac THEN list_induction_tac ⌜ts:T_ex LIST⌝
    THEN asm_rewrite_tac [get_spec ⌜Map⌝, get_spec ⌜rep_T_ex⌝]);
val abs_rep_map_thm = save_pop_thm "abs_rep_map_thm";
```

For the induction conjunct, use representation induction with the predicate that a representation is valid and its abstraction satisfies the proposed predicate. The validity component supplies the representation invariant needed for the constructor step.

```sml
set_goal([], ⌜∀(x:BS) (l:BS LIST) (e:BS)⦁
    e ∈⋎L l ⇒ e ∈⋎L Cons x l⌝);
a (REPEAT ∀_tac THEN strip_tac);
a (rewrite_tac [get_spec ⌜$∈⋎L⌝]);
a (asm_prove_tac []);
val List_mem_cons_thm = save_pop_thm "List_mem_cons_thm";

set_goal([], ⌜∀(bl:BS LIST)⦁
    (∀e⦁ e ∈⋎L bl ⇒ is_T_ex_rep e)
    ⇒ Map rep_T_ex (Map abs_T_ex bl) = bl⌝);
a (∀_tac THEN list_induction_tac ⌜bl:BS LIST⌝
    THEN asm_rewrite_tac [get_spec ⌜Map⌝, get_spec ⌜rep_T_ex⌝]);
a (REPEAT ∀_tac THEN strip_tac);
a (spec_nth_asm_tac 1 ⌜e:BS⌝ THEN all_asm_fc_tac [List_mem_cons_thm]);
a (REPEAT ∀_tac THEN strip_tac);
a (spec_nth_asm_tac 1 ⌜x:BS⌝ THEN asm_prove_tac []);
val rep_abs_map_thm = save_pop_thm "rep_abs_map_thm";

set_goal([], ⌜∀(l:'a LIST) (f:'a → 'b) (Q:'b → BOOL)⦁
    (∀x⦁ x ∈⋎L l ⇒ Q (f x))
    ⇒ ∀y⦁ y ∈⋎L Map f l ⇒ Q y⌝);
a (∀_tac THEN list_induction_tac ⌜l:'a LIST⌝
    THEN asm_rewrite_tac [get_spec ⌜Map⌝, get_spec ⌜$∈⋎L⌝]
    THEN REPEAT strip_tac THEN TRY (asm_fc_tac []));
a (lemma_tac ⌜∀x'⦁ x' ∈⋎L l ⇒ Q (f x')⌝
    THEN1 (REPEAT ∀_tac THEN strip_tac
        THEN spec_nth_asm_tac 3 ⌜x'⌝ THEN asm_prove_tac []));
a (asm_fc_tac []);
a (asm_rewrite_tac [] THEN asm_prove_tac []);
a (lemma_tac ⌜∀x'⦁ x' ∈⋎L l ⇒ Q (f x')⌝
    THEN1 (REPEAT ∀_tac THEN strip_tac
        THEN spec_nth_asm_tac 3 ⌜x'⌝ THEN asm_prove_tac []));
a (asm_fc_tac []);
a (asm_prove_tac []);
val Map_membership_thm = save_pop_thm "Map_membership_thm";

set_goal([], ⌜∀(P:T_ex → BOOL)⦁
    (∀(bs:BS) (ts:T_ex LIST)⦁
        (∀t⦁ t ∈⋎L ts ⇒ P t)
        ⇒ P (abs_T_ex (mk_T_ex_rep (bs, Map rep_T_ex ts))))
    ⇒ ∀(r:BS)⦁ is_T_ex_rep r
        ⇒ is_T_ex_rep r ∧ P (abs_T_ex r)⌝);
a (REPEAT ∀_tac THEN strip_tac);
a (lemma_tac ⌜∀(bs:BS) (bl:BS LIST)⦁
    (∀e⦁ e ∈⋎L bl ⇒ is_T_ex_rep e ∧ P (abs_T_ex e))
    ⇒ is_T_ex_rep (mk_T_ex_rep (bs, bl))
        ∧ P (abs_T_ex (mk_T_ex_rep (bs, bl)))⌝);
a (REPEAT ∀_tac THEN strip_tac);
a (∧_tac);
a (lemma_tac ⌜Map rep_T_ex (Map abs_T_ex bl) = bl⌝
    THEN1 (lemma_tac ⌜∀e⦁ e ∈⋎L bl ⇒ is_T_ex_rep e⌝
        THEN1 asm_prove_tac []
        THEN asm_fc_tac [rep_abs_map_thm]));
a (asm_tac (rewrite_rule [asm_rule ⌜Map rep_T_ex (Map abs_T_ex bl) = bl⌝]
    (list_∀_elim [⌜bs:BS⌝, ⌜Map abs_T_ex bl:T_ex LIST⌝]
        T_ex_rep_closure_thm)));
a (asm_prove_tac []);
a (lemma_tac ⌜Map rep_T_ex (Map abs_T_ex bl) = bl⌝
    THEN1 (lemma_tac ⌜∀e⦁ e ∈⋎L bl ⇒ is_T_ex_rep e⌝
        THEN1 asm_prove_tac []
        THEN asm_fc_tac [rep_abs_map_thm]));
a (lemma_tac ⌜∀t⦁ t ∈⋎L Map abs_T_ex bl ⇒ P t⌝
    THEN1 (lemma_tac ⌜∀e⦁ e ∈⋎L bl ⇒ P (abs_T_ex e)⌝
        THEN1 asm_prove_tac []
        THEN asm_fc_tac [Map_membership_thm]));
a (asm_tac (rewrite_rule [asm_rule ⌜Map rep_T_ex (Map abs_T_ex bl) = bl⌝]
    (simple_⇒_match_mp_rule
        (list_∀_elim [⌜bs:BS⌝, ⌜Map abs_T_ex bl:T_ex LIST⌝]
            (asm_rule ⌜∀(bs:BS) (ts:T_ex LIST)⦁
                (∀t⦁ t ∈⋎L ts ⇒ P t)
                ⇒ P (abs_T_ex (mk_T_ex_rep (bs, Map rep_T_ex ts)))⌝))
        (asm_rule ⌜∀t⦁ t ∈⋎L Map abs_T_ex bl ⇒ P t⌝))));
a (asm_prove_tac []);
a (asm_tac (simple_⇒_match_mp_rule
    (all_simple_β_rule
        (∀_elim ⌜λr:BS⦁ is_T_ex_rep r ∧ P (abs_T_ex r)⌝
            T_ex_rep_induction_thm))
    (asm_rule ⌜∀(bs:BS) (bl:BS LIST)⦁
        (∀e⦁ e ∈⋎L bl ⇒ is_T_ex_rep e ∧ P (abs_T_ex e))
        ⇒ is_T_ex_rep (mk_T_ex_rep (bs, bl))
            ∧ P (abs_T_ex (mk_T_ex_rep (bs, bl)))⌝)));
a (asm_prove_tac []);
val T_ex_rep_abs_induction_thm =
    save_pop_thm "T_ex_rep_abs_induction_thm";

set_goal([], ⌜∀(P:T_ex → BOOL)⦁
    (∀(bs:BS) (ts:T_ex LIST)⦁
        (∀t⦁ t ∈⋎L ts ⇒ P t)
        ⇒ P (abs_T_ex (mk_T_ex_rep (bs, Map rep_T_ex ts))))
    ⇒ ∀(t:T_ex)⦁ P t⌝);
a (REPEAT ∀_tac THEN strip_tac);
a (∀_tac);
a (lemma_tac ⌜is_T_ex_rep (rep_T_ex t)⌝ THEN1
    asm_prove_tac
        [∀_elim ⌜t:T_ex⌝
            (∧_right_elim (∧_right_elim (∧_right_elim
                (get_spec ⌜rep_T_ex⌝))))]);
a (asm_fc_tac [T_ex_rep_abs_induction_thm]);
a (spec_nth_asm_tac 1 ⌜rep_T_ex t⌝);
a (asm_prove_tac
    [∀_elim ⌜t:T_ex⌝ (∧_left_elim (get_spec ⌜rep_T_ex⌝))]);
val T_ex_rep_abs_induction_theorem =
    save_pop_thm "T_ex_rep_abs_induction_theorem";
```

```sml
set_goal([], ⌜
    ∃(mk_T_ex : BS × T_ex LIST → T_ex) (dest_T_ex : T_ex → BS × T_ex LIST)⦁
    (∀ sxs⦁ dest_T_ex (mk_T_ex sxs) = sxs)
  ∧ (∀P:T_ex → BOOL⦁
        (∀(bs:BS)(ts:T_ex LIST)⦁
            (∀t⦁ t ∈⋎L ts ⇒ P t) ⇒ P (mk_T_ex (bs, ts)))
      ⇒ ∀t⦁ P t)⌝);
a (∃_tac ⌜λp:BS × T_ex LIST⦁
        abs_T_ex (mk_T_ex_rep (Fst p, Map rep_T_ex (Snd p)))⌝
    THEN ∃_tac ⌜λt:T_ex⦁
        (Fst (dest_T_ex_rep (rep_T_ex t)),
         Map abs_T_ex (Snd (dest_T_ex_rep (rep_T_ex t))))⌝);
a (rewrite_tac [get_spec ⌜rep_T_ex⌝, T_ex_rep_closure_thm,
    dest_mk_T_ex_rep_thm, pair_clauses, abs_rep_map_thm]);
a (rewrite_tac [rewrite_rule [get_spec ⌜rep_T_ex⌝] T_ex_rep_closure_thm,
    dest_mk_T_ex_rep_thm, pair_clauses, abs_rep_map_thm]);
a (accept_tac T_ex_rep_abs_induction_theorem);
save_cs_∃_thm(pop_thm());
```

```sml
ⓈHOLCONST
│   mk_T_ex : BS × T_ex LIST → T_ex;
│   dest_T_ex : T_ex → BS × T_ex LIST
├──────
│   (∀ sxs⦁ dest_T_ex (mk_T_ex sxs) = sxs)
│∧  (∀P:T_ex → BOOL⦁
│       (∀(bs:BS)(ts:T_ex LIST)⦁
│           (∀t⦁ t ∈⋎L ts ⇒ P t) ⇒ P (mk_T_ex (bs, ts)))
│       ⇒ ∀t⦁ P t)
■
declare_alias ("T", ⌜mk_T_ex⌝);

val dest_mk_T_ex_thm =
    save_thm ("dest_mk_T_ex_thm", ∧_left_elim (get_spec ⌜mk_T_ex⌝));
```

The type T_ex is the closure of the empty set under the constructor mk_T_ex (the first parameter being a byte sequence, and hence not required to be in the set, and the second a finite list of elements from the set).
The set of byte sequences with an empty list of T-expressions seed the iteration.
The set of representatives is then the closure of the empty set under the construction, which is the intersection of all sets closed under the construction.
The set of all byte sequences is thus closed, and therefore ensures that the closure exists and is a subset of that set (the type BS).

The new type can therefore be introduced as the intersection of the closed sets, together with the proof of non-emptiness.
The previously defined constructor and destructor over the representatives can be lifted to the new type to establish consistency of the specification.

A small helper is needed to move between list membership as used in the closure conditions and set membership over the conversion of a list to a set.

```sml
set_goal([], ⌜∀(l:'a LIST) e⦁ e ∈⋎L l ⇔ e ∈ List2Set l⌝);
a (rewrite_tac (map get_spec [⌜List2Set⌝, ⌜$∈⋎L⌝]) THEN fc_tac []);
val List2Set_mem_thm = save_pop_thm "List2Set_mem_thm";
```

## Induction and Recursion over T-expressions

The type T_ex is to be the free algebra generated by the constructor mk_T_ex from the empty set of T-expressions.
It is therefore required to satisfy the following induction principle, which must be proven:

```sml
new_conjecture (["T_ex_induction_thm"], ⌜
    ∀P:T_ex → BOOL⦁
        (∀(bs:BS) (ts:T_ex LIST)⦁
            (∀t⦁ t ∈⋎L ts ⇒ P t)
            ⇒ P (mk_T_ex (bs, ts)))
        ⇒ ∀ t⦁ P t⌝);
```

```sml
set_goal([], ⌜
    ∀P:T_ex → BOOL⦁
        (∀(bs:BS) (ts:T_ex LIST)⦁
            (∀t⦁ t ∈⋎L ts ⇒ P t)
            ⇒ P (mk_T_ex (bs, ts)))
        ⇒ ∀ t⦁ P t⌝);
a (asm_tac (∧_right_elim (get_spec ⌜mk_T_ex⌝)));
a (asm_prove_tac []);
val T_ex_induction_thm = save_pop_thm "T_ex_induction_thm";
```

The induction theorem has the form required by `GEN_INDUCTION_T`. The resulting tactics take a free T-expression variable in the goal conclusion, which must not occur free in its assumptions. The inductive hypothesis states that the property holds for every child of the constructed T-expression. `T_ex_INDUCTION_T` passes that hypothesis to a supplied theorem tactic; `T_ex_induction_tactic` places it among the assumptions.

```sml
val T_ex_INDUCTION_T = GEN_INDUCTION_T T_ex_induction_thm;
val T_ex_induction_tactic = gen_induction_tac T_ex_induction_thm;
```

Induction also gives the other constructor/destructor inverse. The constructor is injective because its arguments can be recovered by the destructor.

```sml
set_goal([], ⌜∀t:T_ex⦁ mk_T_ex (dest_T_ex t) = t⌝);
a (∀_tac THEN T_ex_induction_tactic ⌜t:T_ex⌝);
a (rewrite_tac [dest_mk_T_ex_thm]);
val mk_dest_T_ex_thm = save_pop_thm "mk_dest_T_ex_thm";
```

```sml
set_goal([], ⌜∀p q:BS × T_ex LIST⦁
    mk_T_ex p = mk_T_ex q ⇔ p = q⌝);
a (REPEAT ∀_tac THEN ⇔_tac);
a (asm_tac (app_fun_rule ⌜dest_T_ex⌝
    (asm_rule ⌜mk_T_ex p = mk_T_ex q⌝)));
a (GET_NTH_ASM_T 1 (accept_tac o rewrite_rule [dest_mk_T_ex_thm]));
a (asm_prove_tac []);
val mk_T_ex_eq_thm = save_pop_thm "mk_T_ex_eq_thm";
```

For recursion, the immediate-child relation is well-founded by T-expression induction. The `wfrel` theory supplies a fixed-point theorem for functionals respecting a well-founded relation. The following list congruence lemma establishes the locality needed to apply it.

```sml
set_goal([], ⌜∀ (ts:T_ex LIST) (f:T_ex → 'a) (g:T_ex → 'a)⦁
    (∀t⦁ t ∈⋎L ts ⇒ f t = g t) ⇒ Map f ts = Map g ts⌝);
a (∀_tac THEN list_induction_tac ⌜ts:T_ex LIST⌝);
a (rewrite_tac [get_spec ⌜Map⌝]);
a (REPEAT ∀_tac THEN rewrite_tac [get_spec ⌜Map⌝, get_spec ⌜$∈⋎L⌝]
    THEN REPEAT strip_tac);
a (asm_prove_tac []);
a (list_spec_nth_asm_tac 2 [⌜f:T_ex → 'a⌝, ⌜g:T_ex → 'a⌝]
    THEN asm_prove_tac []);
val T_ex_Map_cong_thm = save_pop_thm "T_ex_Map_cong_thm";
```

```sml
set_goal([], ⌜well_founded (λx y:T_ex⦁ x ∈⋎L Snd (dest_T_ex y))⌝);
a (rewrite_tac [get_spec ⌜well_founded⌝]);
a (REPEAT strip_tac);
a (T_ex_induction_tactic ⌜x:T_ex⌝);
a (spec_nth_asm_tac 2 ⌜mk_T_ex (bs, xs)⌝);
a (GET_NTH_ASM_T 2 (asm_tac o rewrite_rule [dest_mk_T_ex_thm, pair_clauses])
    THEN asm_prove_tac []);
val T_ex_child_wf_thm = save_pop_thm "T_ex_child_wf_thm";
```

```sml
set_goal([], ⌜∀ (step:BS → T_ex LIST → 'a LIST → 'a)⦁
    (λ(g:T_ex → 'a) (t:T_ex)⦁
        step (Fst (dest_T_ex t)) (Snd (dest_T_ex t))
            (Map g (Snd (dest_T_ex t))))
    respects (λx y:T_ex⦁ x ∈⋎L Snd (dest_T_ex y))⌝);
a (rewrite_tac [get_spec ⌜$respects⌝] THEN REPEAT strip_tac);
a (lemma_tac ⌜Map g (Snd (dest_T_ex x)) = Map h (Snd (dest_T_ex x))⌝);
a (bc_tac [T_ex_Map_cong_thm] THEN REPEAT strip_tac);
a (spec_nth_asm_tac 2 ⌜t:T_ex⌝);
a (asm_tac (all_simple_β_rule (list_∀_elim
    [⌜λu v:T_ex⦁ u ∈⋎L Snd (dest_T_ex v)⌝, ⌜t:T_ex⌝, ⌜x:T_ex⌝]
    (get_thm "tc" "tc_incr_thm"))) THEN all_asm_fc_tac []);
a (asm_rewrite_tac []);
val T_ex_step_respects_thm = save_pop_thm "T_ex_step_respects_thm";
```

The following recursion theorem allows the step function to use both the children and their recursively computed results. It is stated over the abstract type, independently of its representation.

```sml
new_conjecture (["T_ex_prim_rec_thm"], ⌜
    ∀ (step:BS → T_ex LIST → 'a LIST → 'a)⦁
        ∃⋎1 (f:T_ex → 'a)⦁
            ∀ (bs:BS) (ts:T_ex LIST)⦁
                f (mk_T_ex (bs, ts)) = step bs ts (Map f ts)⌝);
```

Existence follows from the fixed-point theorem; uniqueness follows by T-expression induction.

```sml
set_goal([], ⌜∀ (step:BS → T_ex LIST → 'a LIST → 'a)⦁
    ∃ (f:T_ex → 'a)⦁ ∀ (bs:BS) (ts:T_ex LIST)⦁
        f (mk_T_ex (bs, ts)) = step bs ts (Map f ts)⌝);
a (∀_tac);
a (strip_asm_tac (⇒_elim (list_∀_elim
    [⌜λ(g:T_ex → 'a) (t:T_ex)⦁
        step (Fst (dest_T_ex t)) (Snd (dest_T_ex t))
            (Map g (Snd (dest_T_ex t)))⌝,
     ⌜λx y:T_ex⦁ x ∈⋎L Snd (dest_T_ex y)⌝] (get_thm "wfrel" "fixp_thm1"))
    (∧_intro T_ex_child_wf_thm
        (∀_elim ⌜step:BS → T_ex LIST → 'a LIST → 'a⌝ T_ex_step_respects_thm))));
a (∃_tac ⌜g:T_ex → 'a⌝);
a (REPEAT ∀_tac);
a (GET_NTH_ASM_T 1 (asm_tac o app_arg_rule ⌜mk_T_ex (bs, ts)⌝));
a (GET_NTH_ASM_T 1 (accept_tac o eq_sym_rule o
    rewrite_rule [dest_mk_T_ex_thm, pair_clauses]));
val T_ex_rec_exists_thm = save_pop_thm "T_ex_rec_exists_thm";
```

```sml
set_goal([], ⌜∀ (step:BS → T_ex LIST → 'a LIST → 'a)
    (f:T_ex → 'a) (g:T_ex → 'a)⦁
    (∀bs ts⦁ f (mk_T_ex (bs, ts)) = step bs ts (Map f ts))
  ∧ (∀bs ts⦁ g (mk_T_ex (bs, ts)) = step bs ts (Map g ts))
  ⇒ f = g⌝);
a (REPEAT ∀_tac THEN strip_tac THEN rewrite_tac [ext_thm] THEN ∀_tac);
a (T_ex_induction_tactic ⌜x:T_ex⌝);
a (list_spec_nth_asm_tac 3 [⌜bs:BS⌝, ⌜xs:T_ex LIST⌝]);
a (list_spec_nth_asm_tac 3 [⌜bs:BS⌝, ⌜xs:T_ex LIST⌝]);
a (lemma_tac ⌜Map f xs = Map g xs⌝ THEN1
    (bc_tac [T_ex_Map_cong_thm] THEN asm_prove_tac []));
a (asm_rewrite_tac []);
val T_ex_rec_unique_thm = save_pop_thm "T_ex_rec_unique_thm";
```

```sml
set_goal([], ⌜∀ (step:BS → T_ex LIST → 'a LIST → 'a)⦁
    ∃⋎1 (f:T_ex → 'a)⦁ ∀ (bs:BS) (ts:T_ex LIST)⦁
        f (mk_T_ex (bs, ts)) = step bs ts (Map f ts)⌝);
a (∀_tac THEN strip_asm_tac
    (∀_elim ⌜step:BS → T_ex LIST → 'a LIST → 'a⌝ T_ex_rec_exists_thm));
a (∃⋎1_tac ⌜f:T_ex → 'a⌝ THEN1 asm_rewrite_tac []);
a (REPEAT strip_tac);
a (asm_tac (list_∀_elim [⌜step:BS → T_ex LIST → 'a LIST → 'a⌝,
    ⌜f:T_ex → 'a⌝, ⌜f':T_ex → 'a⌝] T_ex_rec_unique_thm));
a (asm_prove_tac []);
val T_ex_prim_rec_thm = save_pop_thm "T_ex_prim_rec_thm";
```

For specifications that distinguish empty and nonempty child lists, the following pattern splits the constructor clause. Its step function can use the head and tail as well as their recursive results. It follows from the general recursion theorem by cases on the child list.

```sml
new_conjecture (["T_ex_list_prim_rec_thm"], ⌜
    ∀ (base:BS → 'a)
      (step:BS → T_ex → T_ex LIST → 'a → 'a LIST → 'a)⦁
        ∃⋎1 (f:T_ex → 'a)⦁
            (∀ (bs:BS)⦁ f (mk_T_ex (bs, [])) = base bs)
          ∧ (∀ (bs:BS) (tx:T_ex) (txs:T_ex LIST)⦁
                f (mk_T_ex (bs, Cons tx txs)) =
                    step bs tx txs (f tx) (Map f txs))⌝);
```

```sml
set_goal([], ⌜∀ (base:BS → 'a)
    (step:BS → T_ex → T_ex LIST → 'a → 'a LIST → 'a)⦁
    ∃⋎1 (f:T_ex → 'a)⦁
        (∀ (bs:BS)⦁ f (mk_T_ex (bs, [])) = base bs)
      ∧ (∀ (bs:BS) (tx:T_ex) (txs:T_ex LIST)⦁
            f (mk_T_ex (bs, Cons tx txs)) =
                step bs tx txs (f tx) (Map f txs))⌝);
a (REPEAT ∀_tac);
a (strip_asm_tac (∀_elim
    ⌜λ(bs:BS) (ts:T_ex LIST) (ys:'a LIST)⦁
        if ts = [] then base bs
        else step bs (Hd ts) (Tl ts) (Hd ys) (Tl ys)⌝
    T_ex_prim_rec_thm));
a (∃⋎1_tac ⌜f:T_ex → 'a⌝ THEN1
    asm_rewrite_tac (map get_spec [⌜Map⌝, ⌜Hd⌝, ⌜Tl⌝]));
a (REPEAT strip_tac);
a (GET_NTH_ASM_T 3 (bc_thm_tac o ∀_elim ⌜f':T_ex → 'a⌝));
a (REPEAT ∀_tac);
a (strip_asm_tac (∀_elim ⌜ts:T_ex LIST⌝ list_cases_thm));
a (asm_rewrite_tac (map get_spec [⌜Map⌝, ⌜Hd⌝, ⌜Tl⌝]));
a (asm_rewrite_tac (map get_spec [⌜Map⌝, ⌜Hd⌝, ⌜Tl⌝]));
val T_ex_list_prim_rec_thm = save_pop_thm "T_ex_list_prim_rec_thm";
```

The quantifiers for each clause occur within its conjunct, as required by ProofPower's clausal-definition theorem evaluator. The split pattern precedes the general pattern in the proof context because the general constructor pattern can also match split clauses.

## The Representation of the Free Algebra

The range of `pack_list` is in bijection with `STRING LIST`. It is not in bijection with the free algebra. A list of arbitrary byte sequences includes lists whose elements are not themselves representations of T-expressions.

The consistency witnesses represent a constructed T-expression by applying `mk_NTBSS` to the label followed by the representations of its elements. The set of representations is the inductive subset of `STRING` generated from that clause. It is non-empty: the witness for a constructor applied to `([], [])` has the one-byte representation whose only byte is `END`.

The type `T_ex` is introduced as that subset. The specification of `mk_T_ex` and `dest_T_ex` states that the latter is a left inverse of the former, and that the former satisfies the corresponding induction principle characterising `T_ex` as the free algebra generated by the construction from the empty set; the representation chosen for the consistency witnesses features nowhere in it.

The consistency mechanism in [tlcd002.md](tlcd002.md) is available when a specification paragraph states one of these properties and the automatic prover does not discharge it. An existence theorem is proved and saved with `save_cs_∃_thm`, and the result is then picked up in proof contexts which include 'savedthm_cs_∃_proof', including the SPaDEroot proof context.

## Proof Contexts

The partial context contains proved simplification rules shared by both variants. Constructor equality is also used when stripping assumptions and goal conclusions. Representation-specific inverse rules simplify explicit packing and unpacking without unfolding the representations in abstract T-expression terms. The induction theorem is available explicitly rather than as a rewrite rule.

```sml
add_rw_thms [END_ESC_distinct_thm, ESC_END_distinct_thm,
    mk_NTBS_not_empty_thm, dest_mk_NTBSS_lemma,
    dest_mk_T_ex_rep_thm, dest_mk_T_ex_thm,
    mk_dest_T_ex_thm, mk_T_ex_eq_thm] "'T_ex";
add_st_thms [mk_T_ex_eq_thm] "'T_ex";
add_sc_thms [mk_T_ex_eq_thm] "'T_ex";
add_∃_cd_thms [T_ex_list_prim_rec_thm, T_ex_prim_rec_thm] "'T_ex";
commit_pc "'T_ex";

force_new_pc "T_ex";
merge_pcs ["SPaDEroot", "'T_ex"] "T_ex";
commit_pc "T_ex";

force_new_pc "T_ex1";
merge_pcs ["SPaDEroot1", "'T_ex"] "T_ex1";
commit_pc "T_ex1";
```

Use `T_ex` or its extensional variant `T_ex1` in descendant theories.

## Historical Note

The key algorithms here were described and implemented in the kr subsystem to implement the S-expressions on which the first MCP prototype was based.
Some of this material can be brought forward for use in a new prototype based on T-expressions, which is likely to remain the foundational data structure for SPaDE.

It is the coding implemented by `encode_bytes` and the corresponding decode in [../kr/krcd009.py](../kr/krcd009.py), and exercised by [../kr/krte003.py](../kr/krte003.py).

## Outstanding Proofs

```sml
get_unproved_conjectures "-";
```

## Proformas

```
ⓈHOLCONST
│   
├──────
│   T
■
```

```
Greek Letters
	Γ Δ Θ Λ Ξ Π Σ Υ Φ Ψ Ω
	α β γ δ ε ζ η θ ι κ λ μ ν ξ π ρ σ τ υ φ χ ψ ω
Logic: 	∧ ∨ ¬ ∀ ∃ ⦁ ╳ ≤ ≠ ≥ ∈ ∉ ⇔ ⇒
Set symbols: 𝔹 ℂ 𝔽 ℕ ℙ ℚ ℝ 𝕊 𝕌 ℤ ⊆ ∅ ⊂ ∩ ⋂ ∪ ⋃ ⊖
Arrows: → ⤖ ⤕ ⇻ ↔ ⤀ ⇸ ↣ ↦ ↠ ⤔
Formal Text Brackets: ⌜ ⌝ ⓣ ⓜ ⓩ Ⓢ ■ ┌ └ ╒ ├
Padding symbols	│ ─ ═  Index Brackets ⦏ ⦎
Bracketing symbols: ⟨ ⟩ ⟦ ⟧ ⦇ ⦈
Subscription and Superscription: ⋎ ⋏ ↗ ↘ ↕ Underlining: ⨽ ⨼
Relation, Sequence and Bag Symbols:  ⩥ ▷ ⩤ ◁ ⁀ ↾ ↿ ⊕ ⊎ ⨾ ∘
Miscellaneous: ⊢ ⦂ ≜ ⊥ ⊖
```
