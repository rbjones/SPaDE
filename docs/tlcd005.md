# Draft ASDL for HOL in the SPaDE Repository

**Status:** first draft for discussion. This is an abstract syntax, not a storage format or a completed formal specification.

The candidate ASDL in [tlad018.md](tlad018.md) is used here to describe SPaDE HOL and the repository structures containing its definitions and axioms. The principal sources are the HOL4 sketch in [krcd006.sml](../kr/krcd006.sml) and the account in [krad001.md](../kr/krad001.md), supplemented by [krdd001.md](../kr/krdd001.md) and [krdd002.md](../kr/krdd002.md). They contain enough detail for a draft, but do not agree on every point.

This description uses the sum constructors, labelled fields, sequences `*` and optional fields `?` of the candidate notation. `integer` and `string` are primitive sorts; here `string` stands for an arbitrary finite byte sequence, not necessarily Unicode. Non-negative integers are required where noted below. The primitive representation and the translation of sequences and options into T-expressions remain open.

## General Principles in Representing Abstract Syntax as T-expressions

The arrangements for generic support of abstract syntax while ensuring efficient representation for the foundational HOL logic require thinking about the SPaDE repository housing that abstract syntax in terms of four layers.

Working down from the top we have:

- The Repository layer
- The Language Specific Layer
- The Literal Layer
- The Atomic Layer

T-expressions come as a byte sequence and a tuple of child T-expressions.
The byte sequences serve two distinct roles.
They identify constructors, which given a particular tuple of child T-expressions, determine the kind of abstract syntax node being represented and the particular variant of that node.

As we approach the leaves, they then carry literal values, such as integers or strings, or composite structures formed from them.


- Nodes
  The nodes in such a structure correspond to constructors in the abstract syntax.
  Each such constructor has a name, and a sequence of child nodes corresponding to its arguments in the abstract syntax.
  The T-expression representing a node carries the name of the constructor in its bytes sequence, and its children correspond constituent T-expressions.

- Leaves
  The leaves in the tree represent literal values which as far as the grammar is concerned are indivisible, such as integers or strings.
  They may also be more structured but that structure is not stipulated by the abstract syntax.

## Syntax

The role of the repository is to define a variety of logical contexts, which may be thought of as vocabularies or languages.
To do that it associates names (the vocabulary) with values or constraints (limitations on value expressed by predicates).
Maintenance of consistency is essential, and this is realised by starting with a coherent and rich abstract ontology, requiring that the meanings assigned to names are values in that ontology, and preventing equivocation by ensuring that each name has a unique and well-defined interpretation.

### The Repository Layer

The repository layer is primarily a way of giving unique names to values, and of grouping those named values into a hierarchy of logical contexts or theories.

Theorems are the logical consequences of the various definitions in a given logical context, and it is essential that the record of the context in which a theorem is derived is preserved, even in the face of subsequent evolution of those contexts.
This is why SPaDE repos are WORM (Write Once, Read Many) stores.

This means that if changes are made to the definitions in a logical context, a new version of that context must be created rather than modifying the existing one, and requires that the new versions have distinct names.
So at the top level of the repository we have a folder-like structure in which each increment (version, commit) of the repository corresponds to a new version of a logical context or theory.
We also allow *branches* which form the next layer of the repository.

```asdl
simple_name = Name(string bytes)

relative_name = RelativeName(integer up, simple_name* path)

t_expression = TExpression(string name, t_expression* children)

hol_type = TypeVariable(simple_name name)
         | TypeApplication(relative_name constructor, hol_type* arguments)

term = Variable(simple_name name, hol_type type)
     | Constant(relative_name name, hol_type type)
     | Application(term function, term argument)
     | Abstraction(simple_name variable, hol_type type, term body)
     | Quotation(t_expression value)

type_declaration = TypeDeclaration(relative_name name, integer arity)
constant_declaration = ConstantDeclaration(relative_name name, hol_type type)
signature = Signature(type_declaration* types, constant_declaration* constants)
extension = Extension(signature introduces, term constraint)

signed_hash = SignedHash(string bytes)
parent = Parent(relative_name theory, signed_hash? expected)
theory = Theory(simple_name name, parent* parents,
                signed_hash? parent_context, extension* extensions,
                signed_hash? identity)

folder_entry = FolderEntry(simple_name name, repository_node value)
repository_node = Subfolder(folder contents) | TheoryNode(theory contents)
folder = Folder(folder_entry* entries)
repository = Repository(folder root)
```

`t_expression` describes the already-established abstract T-expression data: a byte-sequence name and a finite list of children. It does not prescribe how the ASDL descriptions or their instances are encoded as T-expressions.

## HOL

A relative name moves up `up` levels from the locus of use and follows `path` down the namespace. `up` is non-negative. Paths for type constructors and constants identify their defining theory and the name introduced there; parent paths identify theories. For example, from a sibling theory the name `RelativeName(1, [Name("misc"), Name("c")])` refers to `c` in `misc`. The precise locus and treatment of versioned path components need to be fixed.

The type and term constructors follow the Cambridge HOL structure described in [krad001.md](../kr/krad001.md#types). The draft records the type of each term variable, as in the ProofPower interface described in [krdd001.md](../kr/krdd001.md), as well as the type of a constant occurrence and of an abstraction's bound variable. The older HOL4 sketch has an untyped `Tmv`; the appropriate treatment of variable identity and binding remains to be settled.

`Quotation` is a provisional way to express a T-expression used as a literal of type `T_ex`, motivated by [tlad015.md](tlad015.md) and [tlad017.md](tlad017.md). Its value may itself represent a HOL term or other syntax. A quoted value is *mentioned*, not evaluated as the term it represents. This constructor does not settle how the same T-expression representation is distinguished in use and mention, or how other literals are represented. The older HOL4 sketch instead uses S-expressions for literals; [krad001.md](../kr/krad001.md#literals) also discusses encoding literals as constants. Relocation is not included as a term constructor: the older sketch includes it, while the later architectural account proposes handling it outside term syntax.

`Sequent` is included for describing deduction, not as a requirement to store theorems inside theories. Whether assumptions are ordered, and how signed theorems and authority levels are represented, are outside this draft.

## Repository

A signature records the type constructors introduced by an extension and their arities, and the constants introduced and their types. Arities are non-negative. The extension's constraint is a closed Boolean term; the signature may be empty. Grammar alone does not establish type correctness, closure, consistency or conservativity.

A theory consists of its name, parent references, and an ordered sequence of extensions. Its context begins with the contexts of its parents and grows through the extensions in order. Parent references use the namespace hierarchy; the resulting theory ancestry is a distinct logical-context hierarchy. Relative names in a signature identify declarations at their point of introduction.

The hash fields are provisional. A parent may carry an expected signed hash; `parent_context` represents the aggregate signed parent-context hash in the HOL4 sketch; `identity` represents a signed hash of the theory. They are optional to allow the unsigned prototype described in [krdd001.md](../kr/krdd001.md). `SignedHash` is opaque: algorithms, signed content, signer identity, verification and the relationship between individual and aggregate hashes remain to be defined. A missing hash supplies no integrity or authenticity guarantee.

Folders contain named entries whose values are folders or theories; in this draft the same folder may contain both. A theory held in a `TheoryNode` has the same name as its enclosing entry. The root is a folder; local versions and branches can be presented through that hierarchy, but their labels and addressing are not fixed here. This general form follows [krdd001.md](../kr/krdd001.md); [krad001.md](../kr/krad001.md#folders) instead says folders contain either theories or folders, not both. The HOL4 sketch also admits numeric folder keys. These alternatives need reconciliation before the namespace and version structure are fixed.

This is the logical view of a repository, not a definition of a native file, pointer, offset, cache, or network location. Parent resolution may cross local repositories. Diasporic and pansophic composition, version history and theorem caches are not specified by this grammar.

## Well-formedness beyond ASDL

The grammar admits structures that are not valid SPaDE repositories. Further rules must address, at least:

- Name uniqueness, resolution and relocation; parent existence and an acyclic theory ancestry; and the constraints on folder names and versioning.
- Type-constructor arities, constant instances, variable binding and application typing in the appropriate context.
- Closed Boolean constraints, the order and scope of introduced names, and the integrity and authenticity of parent and theory references.

The context of an extension includes its parents and preceding extensions; the introduction and constraint of the current extension must be checked together under rules for that kind of extension. The grammar alone makes no claim that an extension is conservative or even consistent.

## Open design points

- The primitive byte-sequence sort, and the encoding of constructors, sequences, options and arbitrary T-expressions in T-expressions.
- Quotation and other literals, the distinction between use and mention, and whether variable occurrences carry types.
- Folder homogeneity, numeric and version keys, the locus of relative names, and how repositories are composed.
- The signed material and representation of context and theory identities, and the separate structure of authenticated theorems.

The grammar is an aid to these decisions, not a resolution of them.
