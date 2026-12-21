# Notes on LLM Fine Tuning

## Introduction

These notes provide information to support the fine tuning of large language models (LLMs) for the SPaDE project.

There are many roles during the development and application of SPaDE which suitably tuned LLMs running on the DGX spark may be suitable.
In the first instance the formal specification of SPaDE, any necessary proof obligations, and the translation of those specifications into implementation of the SPaDE components are key areas where LLMs may assist.

### Some Discussions around This Topic

[Best large local model discussion](https://chatgpt.com/share/6b24e4cc-df7c-83eb-8cb1-3b0ce64b7f95)

[Is it possible to fine tune LLMs incrementally](https://claude.ai/share/4abfcf47-3d56-434f-a585-2c41507249f0) over long periods of time, meanwhile using the part trained increments?

[chatGPT](https://chatgpt.com/share/6b24ef0b-da80-83ed-b831-c08907f172b0?ogimg=plain)
I'm looking to put together a project maximising the contribution to the project of autonomous ai at multiple levels, making full continuous use of my DGX spark.  I anticipate three or four levels of autonomous contribution (in addition to my own input).  At the strategic level leading edge LLMs in the cloud.  At the next level, LLM's running on the DGX, either or both of maximal open weight LLMs with appropriate substantial project related context and smaller LLMs tuned to the project and related technologies, these devoted to high and low level design and coding, and the supervision of alpha-zero type focal AI MCTS RL, and at the lowest level that alpha-zero explorative learning.  What tools would be most appropriate for tuning and running local LLMS?

## Current Thinking

In order for fine tuning to be effective we need some kind of benchmark against which to measure improvements.
Prior to that, training material which presents challenges and provides an oracle for correctness is desirable.
The establishment of such training material is more complex than merely exposing the model to existing repositories and documentation, and will require competent LLM support, for which training on more readily available material will be necessary initially.

The establishment of benchmarks is non-trivial, and the kinds of training material which we are tuning and testing against will be continuously evolving, and we have to start somewhere and at every stage exploit the capabilities we have established to improve the tuning and the benchmarking.

So I'm looking to start with the simplest possible training, and advance incrementally to progressively more advanced capabilities.

This document is therefore intended to be a forward projection outlining the stages as they currently appear and is expected to evolve at every stage in the progress.

## Some Major Stages

### Training in ProofPower HOL

- exposure to relevant repositories and documentation
  - proofpower repo and documentation
  - repos and documentation for other HOL provers:
    - hol light
    - HOL4
    - Isabelle/HOL
  - other sources of formal material
    - Lean
- training in Specification and Proof
  - identification of the points in the ProofPower hol build sequence at which each of the 24 theories is constructed allowing the trainee to attempt the specification and proof required.  This is a relatively benign training environment because dtd files provide detailed guidance on the expected specifications and proofs.
  - extend to materials in ProofPower zed and daz directories 
  - similar exercise in relation to less well structured sources of ProofPower HOL material:
    - maths_egs
    - SPaDE/repo/np
    - SPaDE HOL specifications and metatheory

### Transition to SPaDE repos

This activity progresses in stages following the establishment of various levels of SPaDE capability.

- SPaDE repository structure and navigation
  - understanding the specifications for SPaDE and the MCP interface to the SPaDE capabilities

### Training for SPaDE HOL




## The Use of ProofPower for Tuning

ProofPower provides valuable resources for tuning LLMs to realise capabilities in formal specification using HOL and formal reasoning about those specifications.
It does this by providing examples of such specifications and proofs, and by providing a general authoritative check for the well-formedness of formal specifications and the correctness of proofs.

The structure of the ProofPower design and implementation is particularly helpful in this in virtue of the practice of writing detailed designs for each implementation module, with appropriate naming conventions.

The source material is presented as literate scripts using the document suffix `.pp`, from which formal material either in the programming language SML or the specification language HOL can be extracted.
Each module has a three digit number (say `xyz`), with two source files named:

- dtdxyz.pp detailed design
- impxyz.pp implementation

The designs describe various kinds of entities with varying degrees of formality:

- SML functions which enrich the metalanguage support for specification and proof in HOL
- HOL definitions which determine individual theories to be constructed
- HOL theorems provable in the context of the definitions determining the theory
When the SML is extracted from a dtd, this provides an SML signature, for which the implementation must provide a matching structure.

The implementation then provides an SML structure matching the signature provided in the detailed design.
This 

From these literate scripts, one can extract both the formal specifications and the corresponding implementations as SML code including HOL specifications using the script *ppsml*.

During the build of ProofPower the SML from each module is processed in order, first the detailed design, then the implementation.

There are two main kinds of specification and response.
The first is for SML functions, for which the detailed design provides informal descriptions and formal signatures.
The second is for HOL theories.