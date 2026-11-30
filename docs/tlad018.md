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

1. Are sequences and options part of SpaGL, and if so how are they encoded (above)?
2. Are products needed, or are single-constructor sums sufficient?
3. Which primitive sorts, and how are literals represented and distinguished?
4. How is the semantics of a description (the regular tree grammar) itself represented in HOL, so that the well-formedness checks can be reasoned about?
5. How is a description represented as a T-expression (SpaGL's own abstract syntax), and can it be described in itself?
6. How are T-expression literals quoted within HOL terms (the use/mention design in [tlad017.md](tlad017.md))?
7. What is the interface to the typing layer: binding and contexts are deliberately absent from the grammar layer.
