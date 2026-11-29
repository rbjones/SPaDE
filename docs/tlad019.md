# Language Generic Features in SPaDE

## Introduction

### Notes by RBJ

It would have been natural in the layered structure proposed for the SPaDE repository, to place above the T_expression level, which was intended to be suitable for abstract syntax, the kind of procedural abstract syntax for HOL found in a typical LCF implementation of a HOL interactive theorem prover.
However, SPaDE is not an interactive theorem prover, it is not intended to be used directly by humans in that way, but rather by ASI as a declarative repository and focal reasoning tool.
Furthermore, the divergence from the pure LCF paradigm means that the procedural interface, which would be intended for use by humans in programming proofs and proof facilities, is not, in SPaDE, made available to humans, or even to ASI's, which are intended to interact with a SPaDE MCP server.

In addition to these reason's for reconsidering how the abstract syntax of SPaDE HOL and the SPaDE repository is represented, SPaDE is a *reflexion first* system and has other multi-lingual aspirations which influence the design of its abstract syntax (see: [Multilingual Aspects of SPaDE](tlad017.md)).
The former means that the "metalanguage" in SPaDE is HOL (also the object language), not a functional programming language.
The latter suggests that some kind of systematic generic support for abstract syntax (and the various other structures commonly defined over it) may be beneficial, with the caveat that it should not lengthen the bootstrap to RSI through reflexion.

## Generic Facilities

The diversity of language to be supported suggests that generic facilities, for defining abstract syntax and semantics, might expedite matters.
Some efforts along these lines may be expected.

### ASN1 Support

One approach to generic facilities is the support for ASN1 begun in [ASN1 Generic Abstract Syntax](tlad016.md)

### Reflexion First Approach

A greater level of priority attaches to the possibility of generic facilities more closely connected with the "reflexion first" approach to SPaDE development, in which SPaDE seeks to realise safe Recursive Self Improvement (RSI) through metatheoretic reasoning about its own syntax and inference rules enabling the direct application of advanced reasoning capabilities once formally verified.

Applying generic facilities in implementing support for a reflexive foundational institution involves multiple "meta-" layers, and risks confusion between them, so I will talk here, by way of laying the ground, about those layers.

#### T-Expressions

The first step in this is the adoption of a uniform structure for the syntax of the foundational institution (HOL) and the SPaDE repository, which is convenient for the representation of abstract syntax but not specific to HOL or SPaDE.
That is the T-expression (T_ex).

The T-expression is designed to represent abstract syntax of the kind that we find in an LCF-style interactive theorem prover.
In that context, the abstract syntax is given by a datatype having a set of syntactic categories and for each category a small number of constructors, one for each way of forming an element of that category.
The constructors have a name, perhaps canonically of the form "mk_xxxx" and a fixed set of arguments, each of a type corresponding to  the syntactic categories allowed at that point in the abstract syntax.

We may think of a T_expression as capturing the data associated with such a constructor, having a name (byte sequence) and a (possibly empty) list of T-expressions corresponding syntactic constituents (and the constructor's parameters).
The T-expression is oriented towards the representation of abstract syntax, but not to that of any particular language.
It is therefore suitable for more generic application to abstract syntax.

#### Describing Grammars

In order for there to be such generic facilities, we must have a language for describing grammars, the kind which in computing probably first appeared as Backus-Naur Form (BNF) for the description of context-free grammars.
And of course, for a generic facility in SPaDE we must have a representation of that language as T-expressions.

The first application of that language will be to itself, and the second to SPaDE's HOL and the structure of the entire SPaDE repository.
The generic facilities would then establish a relationship between grammers represented in that way, and the manner in which T-expressions are used to represent the syntax of the language thus described.

The second and more crucial test of the generic facilities will be their ability to describe the structure of SPaDE's HOL and the SPaDE repository, and the efficiency of the resulting representations.

What we need therefore is:

1. The abstract syntax of a language for describing abstract syntax, such as ASDL. This should be given as a T-expression.
2. A semantics for SpaGL in the form of:
    2.1 a checker for well-formedness of abstract syntax descriptions and
    2.2 a checker for the well-formedness of T-expressions according to those descriptions.
3. The syntax of the SPaDE repository expressed in that grammar using that T-expression representation.
4. Generic facilities for editing T-expressions according to a SpaGL grammar.

There are some cycles here which need to be identified and made coherent.
e.g. we have to start with an idea of how a grammar will be represented as a T-expression, before we have nail down the grammar language.


1. A language for describing grammars, represented as T-expressions.
2. A semantics for that grammar description language
3. The syntax of the SPaDE respository expressed in that grammar using that T-expression representation.


### Facilities Supported for the Grammars

The first is the constructors, destructors and discriminators for the syntactic categories described by the grammar, and the checking of well-formedness of T-expressions according to the grammar.

There are then various other necessities for the SPaDE system which will be required in the first instance for HOL, but might then be implemented in a generic manner applicable to other grammars.
For example, the representation of the context necessary for type checking, and the more extended context necessary to capture the logical context which determines the meaning of expressions and in those contexts the checking of type-correctness and the correctness of deductive inference.
