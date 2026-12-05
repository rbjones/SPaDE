# Method for Writing ProofPower HOL Specifications and Proofs

This document outlines methods for writing formal specifications for the SPaDE project using ProofPower HOL.
It clarifies the intended role for such specifications, identifies the context in which those specifications are to be written and seeks to provide the best possible links into the documentation with which agents must be familiar to undertake the specifications successfully.

It is presented in the following parts:

- [The Role of ProofPower HOL in the SPaDE Development](#the-role-of-proofpower-hol-in-the-spade-development)
- [HOL Specification Task Descriptions](#hol-specification-task-descriptions)
- [Writing a HOL Specification or Proof](#writing-a-hol-specification-or-proof)
- [Checking Specifications and Proofs](#checking-specifications-and-proofs)
- [Context for Writing ProofPower HOL Specifications](#context-for-writing-proofpower-hol-specifications)
- [Links to Relevant Documentation](#links-to-relevant-documentation)
- [Supplementary Notes](#supplementary-notes)

## The Role of ProofPower HOL in the SPaDE Development

SPaDE is intended to be a reflexive project, rooted in essentially the same logical system as ProofPower HOL.
It is intended to support "deductive engineering", using reflexive methods, as a service for LLMs using the MCP protocol.

That service has two main components.
The first is the management of knowledge repositories suitable for storing and organizing *declarative knowledge*.
The second is support for logical inference in the context of bodies of declarative knowledge, in the form of *focal deductive intelligence*.

The reflexive nature of the project involves the optimisation of deduction by reasoning about the system.
It includes the verification of derived rules of inference, which may then be executed directly within the system.
This is a form of self-improvement which is to be baked into SPaDE from the outset.
The formal work which is done using ProofPower prior to the establishment of SPaDE capabilities, will, as soon as is practical be migrated into SPaDE native knowledge repositories, as the SPaDE system takes over those responsibilities initially satisfied by ProofPower and github.

The HOL specifications are needed before that functionality is in place, and to ensure the integrity and coherence of the specifications we need something to process them.
ProofPower HOL has been chosen to fulfill that role, which is part of a complex bootstrap operation necessary to get SPaDE off the ground.

## HOL Specification Task Descriptions

A single task description will normally suffice for the entire development of a HOL theory, though this will usually be undertaken in multiple stages.

Those stages will be reflected in successive sections of the specification document itself, and the task description will be progressivelyupdated to identify the section to be addressed by each successive stage in accomplishing the task.
So most of the detailed description of the work will be provided by early stages in the task and will be held in the specification document itself rather than the task description.

The execution of each section of a theory may also be broken into parts.
They would be:

1. An informal description of the part of the theory to be developed in that section of the document.
2. A formal skeleton of that part of the theory, expressed in HOL. A formal skeleton identifies:
	- The types to be introduced, introduced by "new_type" without specification other than their names and arities.
	- The constants to be introduced, introduced by a HOLCONST paragraph giving the names and types with T in the body.
	- Theorems to be proven, introduced by "new_conjecture".
		These may be:
		- the non-emptyness theorem for the representation set for a new type constructor
		- important theorems which the theory must ultimately prove.
	- New axioms to be introduced, introduced by "new_axiom".
		This will be exceptional and only when explicitly called for in the task description.
	3. The completion of the specification of new type constructors or constants, together with any necessary non-emptyness or consistency proofs.

## Writing a HOL Specification or Proof

A SPaDE specification is a markdown document. The SPaDE make files strip the formal text from the markdown and prepare it for processing by ProofPower. ProofPower checks that the script is well-formed.

The HOL specification is embedded in the sml using HOL paragraphs and some sml procedure calls.
Theorems are proven using sml scripts, usually achieving a goal oriented proof approach by the use of the ProofPower goal package.
The development of such proofs is usually an interactive process, and provision is therefore made for agents to interact with ProofPower when an assignment requires theorems to be proven, and also when introducing new type definitions or for establishing the consistency of some constant specifications.
Interactive proof by agents can be undertaken using the pp_step facility in amcd005.py for step-by-step interaction with the ProofPower system.

In general, error free processing of a complete specification document will be a strong indication of its syntactic and logical correctness, and a code review will not be necessary until this is accomplished.

### Creation of New Theories

A document will often create a single ProofPower theory, but may create more than one or may contribute to existing theories.

A new theory is created with `new_SPaDE_theory`, defined in [tlcd002.md](../tlcd002.md):

```sml
new_SPaDE_theory ("theory_name", "parent", []);
```

The procedure opens the parent, removes any previous version of the theory, and creates it. Further parents are the third argument. The name is brief and suggestive of the theory's role.
Naming and the theory listings are in [ampd012.md](ampd012.md).

`spc001.pp`–`spc005.pp` in the ProofPower source `src/hol` are reference for the language and the deductive system. None of them is kept intact. The deductive system remains that of those documents, with minor adjustments, written so that an inference rule can be executed. A rule shown to be sound can then be run. HOL4, Isabelle, and Lean may be read as exemplars. New architectural HOL is this ProofPower HOL in markdown.

The first specification is the theory of T-expressions, in terms of which all architectural specifications are expressed, and which underpins both the specific metatheory of HOL and its representation in SPaDE repositories, as well as providing a more general basis for the representation of abstract syntax and other data structures.

[This is implemented in the SPaDE native repository using byte-sequences which are packed in building complex structures by conversion to and from null-terminated byte-sequences as described in the section on packing in [krdd004.md](../../kr/krdd004.md#encoding-and-decoding-ntbs-and-related-data-types).]

### Management of Proof Contexts

Proof contexts provide theorems for various aspects of theorem proving which are applied by default when reasoning in or with specific theories.
It is helpful to adopt a systematic approach to creating and populating these contexts.
Partial proof contexts are created for each theory, containing the theorems and definitions relevant to that theory, they are then combined to form the complete proof context used during reasoning by combining them with proof contexts of ancestors which are likely to be relevant in the current logical context.

The approach adopted in the SPaDE project is to create a hierarchy of partial proof contexts corresponding to the hierarchy of theories, and to systematically combine them to form the complete proof context for reasoning in each theory.

The basic naming convention is to use the theory name prefixed by "'" for the corresponding partial proof context, and the theory name itself for the complete proof context.
A wrinkle on this is to add a "1" to a complete context for a version which is aggressively extensional, meaning that equations between sets are eliminated in favor of element-wise reasoning.
Generally this will not be done for partial proof contexts, but a variant complete context may be created by adding the partial context to a complete context with the "1" suffix.

The following material is a proforma which may be used as a template for creating and managing proof contexts in the SPaDE project.

```sml
(* Template for creating and managing proof contexts in SPaDE *)

(* this is to set up the proof contexts after the theory has been populated.
"theory_name" throughout should be replaced with the actual name of the theory being set up. *)

(* first finish the partial proof context for the theory.
The empty lists need theorems to be added to them as appropriate for the theory being set up.
They are for applications to:
* rewrite theorems
* stripping the goal term
* stripping terms being added to the assumption list
* recursion principles in the form required for proving
recursive definitions by the automatic consistency 	proof machinery. *)

add_rw_thms [] "'theory_name";
add_st_thms [] "'theory_name";
add_sc_thms [] "'theory_name";
add_∃_cd_thms [] "'theory_name";
commit_pc "'theory_name";

(* then make a complete proof context for the theory by adding the partial context to the parent context *)

force_new_pc "theory_name";
merge_pcs ["parent_context", "'theory_name"] "theory_name";
commit_pc "theory_name";

(* if there is an extensional variant of the parent
and extensional reasoning about sets may be needed
make an extensional variant of the complete proof context for the theory *)

force_new_pc "theory_name1";
merge_pcs ["parent_context1", "'theory_name"] "theory_name1";
commit_pc "theory_name1";
```

## Checking Specifications and Proofs

Checking specifications or proofs involves first updating the relevant makefile to declare the file as a ProofPower HOL source, and then updating it to show the dependency relationships between this and prior specifications.
Make will then strip the formal content from the markdown and submit it to the ProofPower HOL system for checking.

Before running make in a new worktree, in a command shell in the worktree root, source `spade_env.sh` so that the checkout root is on `PPDATABASEPATH`.

If the file is processed without error then the extended ProofPower polyml database will be saved and the log will be placed in a .ldd file.
Otherwise the database will not be updated and the log will be available in an .err file.

If an error occurs and is easily diagnosed, the markdown file can be amended and rechecked using make.

A more interactive approach is more productive when developing a proof.
Run `make` to build and populate a ProofPower spade database up to the point required.
Then execute `pp -d spade` to initiate an interactive session with ProofPower and paste phrases until the definition or the proof is acceptable, maintaining the working sml script in sml fenced parts of the markdown document in progress.

To resume an existing specification, insert `stop;` in the formal text at the point where work continues.
Complete a `make` first, so the prerequisites are in the database and the `.sml` has been stripped from the markdown.
The document being progressed then fails at `stop;`.
Invoke ProofPower and call `use_file` on that script. Loading stops at `stop;`, and work continues from there.
It is essential to re-load the script from the top to ensure that all definitions and previous proof steps are correctly established in the current session, after first deleting any previously saved version of the theory.

### Interactive proof with pp-step

An agent uses `pp-step` for the same kind of session. The program is [amcd005.py](amcd005.py), invoked as `python3 docs/admin/amcd005.py` from the checkout. One invocation submits one Standard ML phrase and returns the text printed up to the next prompt. The first invocation starts `pp` on that checkout's `spade.polydb`. Later invocations use the same process, so the open theory, SML bindings, and the goal stack remain. A phrase of more than one line is still one phrase. Pass it on standard input, or as one argument. The command does not split the text on semicolons.

```sh
python3 docs/admin/amcd005.py 'set_goal([], ⌜T⌝);'
python3 docs/admin/amcd005.py 'a (rewrite_tac[]);
'python3 docs/admin/amcd005.py 'val theorem_name = save_pop_thm "theorem_name";'
python3 docs/admin/amcd005.py stop
```

`stop` ends the process and does not save the database. Do not submit `save`, `save_and_quit`, or `save_and_exit`. The script in the markdown is the record of the proof. `make` checks that script and, on success, saves the checkout database. Stop the session before `make`. One session holds the checkout. A second `pp-step` on the same root reports that the database is in use and does not start another `pp`.

The session sets `PPCHARSET` to `utf8` when it is unset, and puts the checkout first on `PPDATABASEPATH`. The caller does not source `spade_env.sh`. Load a script with ProofPower's `use_file`. Poly/ML `use` rejects the Unicode quotations. Extract the fences, then load the script:

```sh
python3 common/extract_code.py sml < docs/tlcd004.md > /tmp/tlcd004.sml
python3 docs/admin/amcd005.py 'use_file "/tmp/tlcd004.sml";'
```

Parents must already be in the process. A finished `make` of those documents leaves them in `spade.polydb`. In a fresh child they are absent, and the session loads them with `use_file` in dependency order. `new_SPaDE_theory` removes any previous version of the theory it creates, so loading a document again in the same session starts that theory over.

A `stop;` left in a fence makes `use_file` fail at that phrase and leave the session there. That device works through `pp-step`. The usual way to extend a proof is to load the script, then submit the new phrases one at a time.

A proof step is one phrase. `set_goal` opens the goal. Each `a (tactic);` is its own invocation, and the returned text is the goal stack after that tactic. When the stack is clear, `save_pop_thm` names the theorem. `pop_thm` and `save_cs_∃_thm` are used where the document already uses them. Copy the phrases that succeeded back into the `sml` fence. `new_conjecture` records a statement the document does not yet prove. It stays unproved until a saved theorem discharges it.

Submit a complete phrase. An incomplete phrase returns at the continuation prompt, and the next invocation continues it. A phrase that raises an exception is reported in the returned text, and the session stays up. A phrase that has not reached a prompt within two minutes is abandoned and the session is stopped, so the unsaved state of that process is discarded. Once a phrase has been sent, do not send it again. Repeating it can repeat its effect.

`--root DIR` selects the checkout. There is no `--database` option. The database is always `spade.polydb` in that root, a child of `$PPDIR/bld/db/rbjhol.polydb`. If the file is absent, the first call creates it and does not write `$PPDIR/bld/db/spade.polydb`. A theory saved only in some other database is not in a new child. The facility was specified in [amtd006.md](amtd006.md). The steps for a proof are in [ampd012.md](ampd012.md#developing-a-proof).

## Context for Writing ProofPower HOL Specifications

The foundational logical system of SPaDE is substantially similar in the substance if not in form to that of ProofPower HOL.

The relevant context falls under the following headings:

- [Points of Divergence between ProofPower HOL and SPaDE](#points-of-divergence)
- [Documentation for ProofPower HOL](#documentation-for-proofpower-hol)
- [The Theory Hierarchy](#the-theory-hierarchy)

### Points of Divergence between ProofPower HOL and SPaDE

In writing the specifications it is necessary to be aware that the system we are trying to deliver is not the same as ProofPower HOL, even though the logical system is almost identical (as an abstraction).

There are three principal points of divergence.

The first, concerns the reflexive aspects of SPaDE, which demand a new inference rule which allows functions shown to be logically sound to be applied directly in deriving further conclusions within the system.
This intended to make no difference to the theorems which are provable, but simply to shorten proofs.

To make the reasoning about the deductive system efficient, the provision for literal constants is modified to provide convenient support for term literals via an encoding of abstract syntax into byte sequences.

The third point of divergence concerns the claim to universality for declarative languge of the HOL specification language.
The alleged universality attaches not to the bare HOL logical system, but rather to something which SPaDE calls a "universal foundational institution".
This is not the place to explain that concept, but its consequence for the SPaDE logical system is a preference for strong infinity principles, effectively large cardinal axioms.
So the SPaDE variant of HOL will come with strong infinity axioms.

## Links to Relevant Documentation

It is likely that it will be advantageous to provide special extracts of the ProofPower documentation focussing on those aspects which are needed for the specification work required in SPaDE, but this has not yet been done and so a selection of the existing documents is cited here pro-tem.
It may be that an early task will involve creating such extracts, which can then be referenced in subsequent tasks.

There are multiple sources of documentation for ProofPower HOL, so I will provide references to the full range of available materials, together and also identify a compact subset which may be sufficient for most purposes.

The most comprehensive resource is the ProofPower repository at github.com/robarthn/pp.
The build of ProofPower creates the documentation as PDF files but for many purposes it may be more instructive to refer to source files.
SPaDEs use of ProofPower is on the utf8 branch which differs from the main branch in using utf8 character coding throughout.

The SPaDE development environment contains a clone of the utf8 branch of the ProofPower repository, which has been built and therefore contains the executables and the PDF documentation.

The documentation is also available online at:

    https://www.lemma-one.com/ProofPower/doc/doc.html

Only a few of the ProofPower manuals are relevant to SPaDE.

The relevant documents are:

- [usr001.pdf]($PPDIR/bld/doc/usr001.pdf) - ProofPower - Document preparation
This described how to prepare ProofPower source material as literate scripts in LaTeX documents.
This is not in itself directly relevant to SPaDE which does not make use of this machinery, and is not intended to accept or deliver concrete syntax.
But it may be helpful if referring to PeoofPower source documents and for constructing specifications before SPaDE reaches it target modes of operation, at which stage, though SPaDE uses "SML" embedded in markdown, the SML is a dialect augmented by ProofPower for the presentation of HOL paragraphs.
Until the specifications are transferred into a SPaDE native repository, this will remain the way in which HOL is used in practice for the development of SPaDE.

The following documents are linked to online copies at lemma-one.com in versions not quite the same as those which are build by the SPaDE development environment from the utf8 branch of the ProofPower repository.
Developers can access the latter at $PPDIR/bld/doc.

- [ProofPower - Document preparation]( $PPDIR/bld/doc/usr001.pdf) - (usr001.pdf) This manual describes how to prepare ProofPower source material as literate scripts in LaTeX documents.
This is not how its done in SPaDE, but the paragraph structures whereby HOL is embedded in LaTeX are the same as those which SPaDE uses for embedding HOL in markdown.
It might also be helpful in reading source documents from ProofPower.
- [ProofPower - Tutorial Manual](https://www.lemma-one.com/ProofPower/doc/usr004.pdf) - (usr004.pdf) A lightweight tutorial for ProofPower HOL.
- [ProofPower - Description](https://www.lemma-one.com/ProofPower/doc/usr005.pdf)- (usr005.pdf) This manual provides an account of the concrete syntax of ProofPower HOL. 
- [ProofPower - HOL Tutorial Notes]($PPDIR/bld/doc/usr013.pdf) - (usr013.pdf) A more substantial tutorial for ProofPower HOL.
- [ProofPower - HOL Reference Manual](https://www.lemma-one.com/ProofPower/doc/usr029.pdf) - (usr029.pdf) A comprehensive reference both for the theories provided with ProofPower HOL and for the functions available (and other objects) in the SML meta-language for programming proofs and extending the functionality of the tool.

SPaDE uses a minimal part of the ProofPower HOL theory hierarchy in its specifications.
This is important to minimise the complexity of reflexive features of SPaDE.

SPaDE specifications are children of `SPaDEroot` ([tlcd002.md](../tlcd002.md)), or of a theory which descends from it. `SPaDEroot` is opened on `rbjmisc`, from `retro/np`. The present context is the ancestry of `rbjmisc` together with `SPaDEroot`. Transition to minimal context is eventually intended, but is not a short term priority.  That reduction is deferred in [tlcd002.md](../tlcd002.md).

It will therefore be helpful to agents contributing to the SPaDE specifications to be aware of what is available in `rbjmisc`,  `SPaDEroot`, the ancestry of `basic_hol`.

The ancestry of basic_hol is documented in the ProofPower HOL reference manual [usr029](https://www.lemma-one.com/ProofPower/doc/usr029.pdf).
A more compact presentation of the ancestors of basic_hol may be found in HTML at :https://www.rbjones.com/rbjpub/pp/pptheories.html

It may however be instructive for agents seeking to contribute specifications to refer to the source file which create the theories. These source files are located in the `src` directory of the ProofPower repository and the directory SPaDE/repo/np.

The names of the relevant files are as follows:


| Theory name | Source files 
|--------------|-------------
| min | imp006.pp 
| log, init, misc | dtd023.pp, imp023.pp 
| pair | dtd023.pp, imp023.pp 
| list | dtd039.pp, imp039.pp 
| char | dtd040.pp, imp040.pp
| rbjmisc | t006.pp, t010.pp


The following formal specifications of ProofPower HOL and the HOL proof system are particularly relevant since some of these specifications will be rewritten for SPaDE, with the intention that there is no substantive change to the deductive system.

There is also a philosophical narrative (in SPaDE's [Synthetic Philosophy](../tlad001.md#synthetic-philosophy)) concerning the universality of a foundational institution, closely related to this logical system, the precise formal articulation of which will involve an account of the semantics.

The source files are available in the development environment at $PPDIR/src/hol/

- [spc001.pdf]($PPDIR/bld/doc/spc001.pdf) - HOL Formalised: Language and Overview
- [spc002.pdf]($PPDIR/bld/doc/spc002.pdf) - HOL Formalised: Semantics
- [spc003.pdf]($PPDIR/bld/doc/spc003.pdf) - HOL Formalised: Deductive System
- [spc004.pdf]($PPDIR/bld/doc/spc004.pdf) - HOL Formalised: Proof Development System
- [spc005.pdf]($PPDIR/bld/doc/spc005.pdf) - HOL Formalised: Formal Design of the Logical Kernel

The theories created by these files are also available in the spade.polydb ProofPower database.

## Supplementary Notes

There are some eccentricities in the character set used by ProofPower which may not be as easily identified by the documentation as is desirable.

### Variable Binding

Since it is based on a pure lambda calculus, all variable binding in ProofPower HOL is done by applying a function to a lambda abstraction, but in the concrete syntax, the lambda is replaced by the name of the relevant function.
In the most common example, universal quantification, the function is called ∀ which is followed by the variables being bound and the character `⦁` not `.`.
For instance, the expression ⌜∀x⦁ P(x)⌝ is syntactic sugar for applying the ∀ function to the lambda abstraction ⌜λx⦁ P(x)⌝.
Note that when supplying a HOL term in an SML script "term quotes" (`⌜⌝`), sometimes known as "quine corners" must be used to delimit the term, not conventional quotation marks.

### Specification Paragraphs

Another point to note is that when constants are defined in specification paragraphs, e.g. that introduced by `ⓈHOLCONST`, the vertical lines on the left should be formed using the character "│" rather than a conventional vertical bar "|".

### Other non-ascii Symbols

In a HOL specification (the version we are using) arbitrary UNICODE characters may be used (though some configuration may be required).
Commonly used non-ascii symbols include:

```
Greek Letters
	Γ Δ Θ Λ Ξ Π Σ Υ Φ Ψ Ω
	α β γ δ ε ζ η θ ι κ λ μ ν ξ π ρ σ τ υ φ χ ψ ω
Logic: 	∧ ∨ ¬ ∀ ∃ ⦁ × ≤ ≠ ≥ ∈ ∉ ⇔ ⇒
Set symbols: 𝔹 ℂ 𝔽 ℕ ℙ ℚ ℝ 𝕊 𝕌 ℤ ⊆ ∅ ⊂ ∩ ⋂ ∪ ⋃ ⊖
Arrows: → ⤖ ⤕ ⇻ ↔ ⤀ ⇸ ↣ ↦ ↠ ⤔
Formal Text Brackets: ⌜ ⌝ ⓣ ⓜ ⓩ Ⓢ ■ ┌ └ ╒ ├
Padding symbols	│ ─ ═  Index Brackets ⦏ ⦎
Bracketing symbols: ⟨ ⟩ ⟦ ⟧ ⦇ ⦈
Subscription and Superscription: ⋎ ⋏ ↗ ↘ ↕ Underlining: ⨽ ⨼
Relation, Sequence and Bag Symbols:  ⩥ ▷ ⩤ ◁ ⁀ ↾ ↿ ⊕ ⊎ ⨾ ∘
Miscellaneous: ⊢ ⦂ ≜ ⊥ ⊖
```
### Consistency Proofs

In writing HOL specifications for ProofPower constant definitions (which include all types of term), are introduced using a ⓈHOLCONST specification paragraph.
These allow a freedom of expression similar to the paragraphs in the specification language Z, which does not require specifications to be conservative.
But ProofPower HOL does require definitions to be conservative, non-conservative extensions must be introduced by explicit axioms.

In enforcing this constraint ProofPower will attemp to prove automatically that an extensions is conservative, by demonstrating that there already is a function available with the required characteristics.
Thus, if asked to intoduce a constant C such that P(C) ProofPower will attempt to prove that ⌜∃x⦁ P(x)⌝.

If it cannot do so, then the specification is made with a caveat which makes consistency provable, but will have to be discarged before the constant can be shown to have the required property.
This works fine, but makes theory listings more obscure.
SPaDEroot provides a mechanism to undertake a consistency proof which is beyond the automatic prover before the specification is introduced, yielding a conservative extension with a clearer theory listing.
It is nevertheless generally preferable to present the specification in a form which can be proven automatically, without requiring the additional consistency proof mechanism.
This is particularly important, for example, when the definition is recursive, because manual proofs of consistency are a lot harder than casting the definition in a form that can be automatically verified.
Examples of such definitions can be found in the theory LIST.

There is also a proof requirement to be discharged before introducing a new type constructor, which is done by identifying set of objects which represent the new type (and will be in bijection with the new type) and which must be shown to be non-empty since HOL types are required to be non-empty.
