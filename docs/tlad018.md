# ASDL support in SPaDE

**Status**: first draft for discussion.
The proposal in the section "A Candidate ASDL for SPaDE" is a starting guess to be refined, not a decision.

## Context

[Language Generic Features in SPaDE](tlad019.md) calls for generic facilities for describing abstract syntax, built on T-expressions, and proposes a grammar description language.
The grammar description language(s) to be used is not yet settled, and is would not be impossible for more than one to be supported.
This document progresses the possibility that ADSL or a close relative will be suitable, particularly for describing the abstract syntax  of HOL and of the SPaDE repository itself.
If ADSL were found to be suitable for those purposes, this would not mean that other languages might be used for some languages supported in SPaDE by term T-expression literals.
It was initially intended to call the SPaDE notation for defining abstract syntax *SpaGL*, but the current expectation is that a language sufficiently close to ASDL will do the job and no special name is required.

We are therefore concerned here with the use in SPaDE of ASDL, the Zephyr Abstract Syntax Description Language (Wang, Appel, Korn and Serra, *The Zephyr Abstract Syntax Description Language*, USENIX DSL 1997).
It was designed for exactly this purpose: describing the abstract syntax of programming languages and compilers independently of any one implementation language.
This differs from the approach of [ASN1 Generic Abstract Syntax](tlad016.md), which started from a much larger notation designed for data interchange.

The framing is that SPaDE is monolingual in its foundation (one foundational institution) but pluralistic in the languages it describes.
The grammar language is therefore itself part of the foundation and is kept as small as possible.
Its work is layered:

1. *Grammar*: which T-expressions are well-formed instances of which syntactic categories.
2. *Typing*: the context-dependent well-formedness (e.g. type-correctness) of terms, built on the grammar layer.
3. *Inference*: the deductive systems defined over the typed syntax.

This document concerns only the first layer.

The notation described below is reconstructed from memory of the Zephyr paper and must be checked against it before details are relied upon.
An initial application to HOL and repository syntax is given in [tlcd005.md](tlcd005.md).

## A Candidate ASDL for SPaDE

### Descriptions and sorts

A description is a set of named *sorts* (syntactic categories).
Each sort is defined either as a sum type or as a product type.

A **sum** is a choice among constructors, each with a name and a possibly empty list of fields.
A **product** is a single anonymous tuple of fields.

```
sort = Constructor1(field, field, ...)
     | Constructor2(field, ...)
     | Constructor3

sort = (field, field, ...)
```

### Fields

```
field = sort_name [label]       -- exactly one
      | sort_name* [label]      -- sequence: zero or more
      | sort_name? [label]      -- option: zero or one
```

- Fields are identified by position.
  Labels are documentation only.
- A field's type is a sort of the same description, or a primitive sort.
  Recursion and mutual recursion are allowed.
- Everything is first order: no parametrised sorts, no subtyping, no binding.
- Constructor names are unique within a description.

### Primitive sorts

ASDL leaves the primitives to the host language.
For SPaDE they must be fixed.
Provisionally: `identifier`, `integer` and `string`, all with canonical byte-sequence representations, since the T-expression name is a byte sequence.

### Example

```
type = TyVar(identifier)
     | TyApp(identifier, type*)

term = Var(identifier, type)
     | Const(identifier, type)
     | App(term, term)
     | Abs(term, term)
```

### Omitted from ASDL

- *Attributes* (extra fields attached to every constructor of a sum, used for source positions).
  These concern concrete syntax.
- *Pickling formats* and generated language bindings.
- *Modules and imports*.
  Organisation of descriptions in the repository is a separate matter.

### Semantics

A description denotes a regular tree grammar.
A value is well-formed for a sort if its constructor belongs to that sort and each child is well-formed for the sort required by the corresponding field.
Well-formedness checking is therefore a recursive membership test.

## Mapping to T-expressions

A T-expression has a name (a byte sequence) and a possibly empty list of T-expressions.

- A constructor application maps to a T-expression named by the constructor, whose children are the fields in order.
- A primitive value maps to a leaf T-expression whose name carries the literal.
  How a leaf is distinguished from a nullary constructor, and how the primitive sort of a literal is determined, is open.
- A product value needs a convention, since it has no constructor name, e.g. a reserved tuple name.
- Sequences and options are the awkward case.
  Options for consideration:
  1. encode each as a single child with a reserved list or option name;
  2. flatten a sequence when it is the last field;
  3. omit them from SpaGL and define lists and options as ordinary recursive sorts.

## Open Questions

1. Are sequences and options part of SPaDE ASDL, and if so how are they encoded (above)?
2. Are products needed, or are single-constructor sums sufficient?
3. Which primitive sorts, and how are literals represented and distinguished?
4. How is the semantics of a description (the regular tree grammar) itself represented in HOL, so that the well-formedness checks can be reasoned about?
5. How is a description represented as a T-expression (ASDL's own abstract syntax), and can it be described in itself?
6. How are T-expression literals quoted within HOL terms (the use/mention design in [tlad017.md](tlad017.md))?
7. What is the interface to the typing layer: binding and contexts are deliberately absent from the grammar layer.

### Provisional Answers and Supplementary Notes

Note the decision that we can stay close enough to ASDL that we don't need a special name for the grammar description language (SpaGL is retired), we are working with a subset of ASDL and debating the semantics, i.e. the mapping of ASDL grammars to T-expressions and the relationship between those T-expressions and the sets of valid T-expressions they determine.

1. Yes, option 1 is adopted for sequences and options in SPaDE ASDL.

2. Products are needed, but labelled fields would be an unnecessary complication, unless as suggested they are mere commentary and do not affect the encoding.

3. In addition to coding the constructions as T-expressions, there is a built in sort of T-expressions, T_ex.
This is for mention rather than use of a T-expression, and therefore in it T-expressions do not have to conform to the  well-formedness constraints provided by the ASDL grammar, any T-expression will do.
The HOL logic will have primitive conversions for disassembling the  T-expressions when they appear as term literals. Other languages may have similar features.
For the support of other kinds of literal in HOL, we do not need additional mechanisms, we just need to define HOL functions which interpret the byte sequences as objects of the required type (these are not syntactic sorts), e.g. a function of type T_ex -> int for interpreting a T-expression as an integer literal.  Normally these will not expect any constituent T-expressions and this would be determined by the relevant concrete syntax, which we are not considering.

4 & 5. Each ASDL grammar determines a set of T-expressions.  The grammar of ASDL in ASDL determines the representation of ASDL grammars as T-expressions.
Each syntactic structure in the ASDL grammar maps to a T-expression whose byte sequence is the name of the constructor and whose children are the T-expressions representing its constituents.


  ⓈHOLCONST
  | sort1 sort2 ... sortN: T-expression
  ├───────
  |  sort1= T ("constructor name", [list of field types])
  |∧ sort2= T ("constructor name", [list of field types])
  ...
  ■

The we write specifications in HOL of the various language generic facilities supported by SPaDE, parameterised by the ASDL grammar represented as a T-expression.
The first is just well-formedness preserving editing, which then gets enhanced by other well-formedness constraints and transformations as needed.
These will either need language specific plugins, or another way of capturing generic well-formedness constraints and transformations that can be applied across different ASDL grammars.
Initially the genericism may be limited in its scope.

6. The distinction between use and mention of T-expressions is determined by the position of the T-expression in the tree.
To mention a T-expression you must refer to it in a term literal, and it can then be disassembled using primitive conversions in the HOL logic.
Those conversions are not applicable to arbitrary terms but only to term literals.
The term literal constructor is like a quotation mark.
All other literals are given as term literals, usually with empty lists of T-expressions, so the content is in the byte string, instead of a constructor name.

7. Not yet determined. Possibly a language specific pack of functions for checking well formedness of each constructor will be associated with each language grammar.