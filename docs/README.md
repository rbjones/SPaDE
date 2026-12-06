# SPaDE Project Philosophy, Architecture, and Administration

This directory covers those aspects of the [SPaDE](tlad001.md#spade) project which are not specific to any one component, primarily concerning philosophical background, architecture, and administrative matters.

The material is presented in the following categories:

- [Philosophy](#philosophy) - SPaDE's "synthetic philosophy"
- [Architecture](#architecture) - top level design and its rationale
- [Formal Specifications](#formal-specifications)
- [Chat Logs](#chat-logs)
- [Plans and Strategy](#plans-and-strategy)
- [Admin Directory](admin/README.md) - plans, processes, methods, standards, task descriptions and guidelines for contributors.
- [Miscellanea](#miscellanea)

I am a philosophically inclined, retired software engineer, with particular interests in the formal foundations of mathematics, generalised to declarative knowledge as a whole, and in the role which formal representation and reasoning can play in the engineering of intelligent systems.
I am free to work on whatever I choose, and look for the problems to which I might be able to contribute.

The rationale begins with a speculation, underpinned by evolutionary imperatives, on the future of intelligent systems over the next billion years.
As intelligence spreads from Earth across the galaxy and perhaps beyond, the dominant forms of intelligent systems will be those most effective in self-proliferation, a general principle which applies beyond the particulars of the evolution of life on Earth.

Anticipating the forms of intelligent systems over such timescales is difficult, but some features can reasonably be predicted.
Success will be fueled by knowledge.
The growth of knowledge is a collaborative endeavour.
Certain prominent forms of knowledge are *additive* (bodies of knowledge which aggregate consistently), and can be given solid but slender foundations, building on a small number of fundamental concepts and principles.
Such foundations can be made formally precise, admit reliable deductive elaboration and application and are susceptible to focal methods.
These enable productive reasoning about the world using abstract models and thereby support the engineering of self-proliferating of intelligent systems.

The progression of SPaDE is intended as an engineering process in which the means to proliferation are engineered and applied by ever advancing intelligent infrastructure exploiting and continually advancing a distributed shared repository of [declarative knowledge](tlad001.md#declarative-knowledge).
Its progress is underpinned and supported by a constructively oriented philosophy which provides epistemological and logical foundations as well as addressing the ethical and aesthetic norms which are intended to guide the project and its outcomes.
Philosophy and architecture are intertwined and therefore begin together with:

## Philosophy

The [seminal insights](tlph009.md) upon which the [SPaDE](tlad001.md#spade) architecture is based include:

1. That there are universal representations for [declarative knowledge](tlad001.md#declarative-knowledge), the simplest of which is the polymorphic higher order logic derived from Alonzo Church's Simple Theory of Types (which is adopted by SPaDE).

2. That all deductive reasoning takes place in *[perfect information spaces](tlad001.md#perfect-information-space)*, which are domains in which intelligence can most effectively be delivered by *[focal](tlad001.md#focal)* methods rather than by large language models.

Further elaboration of the '[synthetic philosophy](tlad001.md#synthetic-philosophy-spade)' which underpins the project, and the architecture for proliferation which emerges from it, appears in the *[docs](README.md)* directory:

- [tlph001.md](./tlph001.md) - A STEM Fantasy and Ethical Consequence
- [tlph002.md](./tlph002.md) - [Synthetic Philosophy](tlad001.md#synthetic-philosophy)
- [tlph003.md](./tlph003.md) - An [Epistemological Stack](tlad001.md#epistemological-stack)
- [tlph004.md](./tlph004.md) - Logical Foundations for SPaDE
- [tlph005.md](./tlph005.md) - The [Deductive](tlad001.md#deduction) Paradigm Shift
- [tlph006.md](./tlph006.md) - Philosophy and Architecture
- [tlph007.md](./tlph007.md) - Universality in the Representation of [Declarative Knowledge](tlad001.md#declarative-knowledge)
- [tlph008.md](./tlph008.md) - On the Expressiveness of Declarative Languages
- [tlph009.md](./tlph009.md) - SPaDE Seminal Insights
- [tlph010.md](./tlph010.md) - Universal Foundational Institutions
- [tlph011.md](./tlph011.md) - Standards, Norms and Values in SPaDE
- [tlph012.md](./tlph012.md) - The purpose of SPaDE
- [tlph013.md](./tlph013.md) - Foundational Ontologies
- [tlph014.md](./tlph014.md) - The Rationale for SPaDE
- [tlph015.md](./tlph015.md) - The Evolution of Intelligent Systems
- [tlph017.md](./tlph017.md) - Knowledge in SPaDE
- [tlph018.md](./tlph018.md) - Deduction in SPaDE
- [tlph019.md](./tlph019.md) - Synthetic Metaphysics
- [tlph020.md](./tlph020.md) - Skepticism and Authority in SPaDE
- [tlph021.md](./tlph021.md) - A History of Deduction
- [tlph022.md](./tlph022.md) - The Evolution of Intelligence
- [tlph023.md](./tlph023.md) - Evolutionary Threads
- [tlph024.md](./tlph024.md) - The Evolution of Evolution
- [tlph025.md](./tlph025.md) - A Waypoint for Deduction
- [tlph026.md](./tlph026.md) - Synthetic Norms

## Architecture

The contribution sought by this project to that purpose is in two principle areas.
The first is concerned with the management of that shared repository.
The second with the architecture and fundamental core of the deductive intelligence which is considered the engine of proliferation.

- [tlad001.md](./tlad001.md) - The [SPaDE](tlad001.md#spade) glossary
- [tlad002.md](./tlad002.md) - [SPaDE](tlad001.md#spade) Project Aims and Ambitions
- [tlad003.md](./tlad003.md) - [SPaDE](tlad001.md#spade) Project Structure
- [tlad004.md](./tlad004.md) -  Perspectives on [SPaDE](tlad001.md#spade)
- [tlad005.md](./tlad005.md) - [Perfect Information Spaces](tlad001.md#perfect-information-space) and [Focal Methods](tlad001.md#focal-engineering)
- [tlad006.md](./tlad006.md) - Views of [SPaDE](tlad001.md#spade) Repositories
- [tlad007.md](./tlad007.md) - [Deductive Engineering](tlad001.md#deductive-engineering)
- [tlad008.md](./tlad008.md) - The [Focal Stack](tlad001.md#focal-stack)
- [tlad009.md](./tlad009.md) - Background to the Rationale for SPaDE
- [tlad010.md](./tlad010.md) - The First Singular Focus
- [tlad011.md](./tlad011.md) - On the Rationale for SPaDE
- [tlad012.md](./tlad012.md) - Knowledge Repository Data Structures and Interfaces
- [tlad013.md](./tlad013.md) - The SPaDE Deductive Kernel
- [tlad014.md](./tlad014.md) - Cryptography in SPaDE
- [tlad015.md](./tlad015.md) - SPaDE Universality and Reflexion in Practice
- [tlad016.md](./tlad016.md) - ASN1 Generic Abstract Syntax
- [tlad017.md](./tlad017.md) - Multilingual Aspects of SPaDE
- [tlad018.md](./tlad018.md) - ASDL as the Basis for SpaGL
- [tlad019.md](./tlad019.md) - Language Generic Features in SPaDE

## Formal Specifications

- [tlcd001.md](./tlcd001.md) - SPaDE formal specification - Overview and Abstract Syntax
- [tlcd002.md](./tlcd002.md) - The SPaDE Root Theory
- [tlcd003.md](./tlcd003.md) - Strong Infinity
- [tlcd004.md](./tlcd004.md) - The Theory of T-expressions
- [tlcd005.md](./tlcd005.md) - Draft ASDL for HOL and the SPaDE Repository

## Chat Logs

- [tlcl001.md](./tlcl001.md) - Chat Log: Strategy and Plan for Top-Level Philosophy and Architecture Documentation

## Plans and Strategy

- [tlpl001.md](./tlpl001.md) - Strategy and Plan for Top-Level Philosophy and Architecture Documentation

## Task Descriptions

- [tltd001.md](./tltd001.md) - Task Description: SPaDE Formal Specification - Overview and Abstract Syntax
- [tltd002.md](./tltd002.md) - Task Description: Prepare the SPaDEroot Theory
- [tltd003.md](./tltd003.md) - Task Description: Strong Infinity
- [tltd004.md](./tltd004.md) - Task Description: The Theory of T-expressions

## Miscellanea

- [tlmc001.md](./tlmc001.md) - My Purpose in initiating SPaDE
- [tlmc002.md](./tlmc002.md) - From Synthetic Epistemology to SPaDE
- [tlmc003.md](./tlmc003.md) - The Purpose of SPaDE
- [tlmc004.md](./tlmc004.md) - A SPaDE perspective on "Solve Everything"

## Theory Listings

- [ordinals](./ordinals.th.md) - The Theory "ordinals"