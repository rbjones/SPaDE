# Admin Meta-Task-Description

## Introduction

This is the top level task description for the administrative aspects of the SPaDE development framework.
This covers all aspects of project management, with a particular focus on ensuring that effective and well documented working practices are in place and evolve to meet the needs of the project and take full advantage of the resources available to the project, particularly in relation to the exploitation of the rapidly evolving capabilities of AI and other advanced technologies.

The SPaDE project is a *reflection first* formal methods support system, and anticpates a future in which development of systems and solutions is wholly or predominantly conducted by intelligent agents which interact using formal structures rather than natural languages.
A first step in that direction is the transfer into a SPaDE native repository of the entire SPaDE project, currently held in a git repo hosted at github.
For that reason, we will continually seek to render substantive content in formal content, though clear communication will for some time continue to depend on the use of natural English.

In addition to providing here links to the task descriptions which properly belong in the admistrative and project management domains, this document will identify and link to the meta-tasks covering each of the main project areas.
Those meta-tasks will be documented in the directory housing the subsystem as task description number zero in that directory.

The rest of this document is structured as follows:

- [Meta-Task Descriptions](#meta-tasks-descriptions)
- [Administrative Tasks](#administrative-tasks)
- [Near Term Priorities for Administrative Work](#near-term-priorities-for-administrative-work)
- [Regularly Scheduled Tasks](#regularly-scheduled-tasks)

## Meta Tasks-Descriptions

These meta-tasks correlate with directories in the SPaDE repository, and represent areas of responsibility which will replace the role distinctions previously documented (a comprehensive review of admin documentation is needed to bring it all in line with recent practices and the evolving structure of the project).

The current set of subsystem meta-task documents includes the following:

- amtd000: Admin meta-task-description (this documents the administrative meta-task)
- [tltd000](../tltd000.md): Philosophy and Architecture meta-task-description
- [krtd000](../../kr/krtd000.md): Knowledge Representation meta-task-description
- [dktd000](../../dk/dktd000.md): Deductive Kernel meta-task-description
- [ditd000](../../di/ditd000.md): Deductive Intelligence meta-task-description
- [mcptd000](../../mcp/mcptd000.md): MCP meta-task-description
- [intd000](../../int/intd000.md): Onboarding meta-task-description
- [outtd000](../../out/outtd000.md): Outreach meta-task-description

The point of enumerating these here is that this document then provides the root of a hierarchy of task descriptions which can be used to schedule not only administrative work but all work on the project, and thereby facilitate continuous transition from human to agentic execution.

## Administrative Tasks

There are at present three main areas where progress is expected in the administrative domain:

- [Admin Documentation](#admin-documentation)
- [Local Software Stack](#local-software-stack)
- [Parallel Autonomous Agentic Development](#parallel-autonomous-agentic-development)

### Admin Documentation

This area covers all categories of documentation in the docs/admin directory, particularly those which govern the way development is conducted throughout SPaDE.

At present the administrative documentation in directory `docs/admin` is in a state of transition to better support the concurrent application of agents to the SPaDE development, and to enable full use to be made of local computational resources and capabilities.
This is at present being undertaken interactively by the project leader with assistance grok build and copilot.

A first stage in taking the administrative documentation into the new regime will involve informal articulation of principle areas where advances are needed and the purpose and direction of those changes.
Following such an informal prospectus, we will move to more formality making room for autonomous contrubutions from appropriate agents.

This area also addresses the question of how these kinds of documentation can be formalised for use in environments where use of the English language is not necessary or desired.
This begins with trialing the use of YML for structuring administrative documentation.
Despite seeking more formal documentation, so long as people and LLMs are central to the effort English will remain an important tool in clear communication.
SPaDE itself is not expected ever to have non-trivial natural language capabilities, and its use by humans will be mediated by other technologies suited to natual language dialogue.

### Local Software Stack

This area concerns the software environment required for the local development and operation of SPaDE.
The aministrative domain is responsible not merely for documenting the software stack, but also for researching the requirements and for configuring and tuning the software.
In particular it is responsible for chosing open weight LLMs suitable for local use, for tuning suitable models for tasks important to the development and operation of SPaDE, and for those establishing the wherewithal for training the alph-zero type models intended to support deductive intelligence.

Alongside those strategic areas, there are likely to be many short term initiatives essential to progressing the bootstrap which transfers ongoing SPaDE development into SPaDE native repositories.

An immediate priority for the bootstrap process is software to enable agents to write specifications and construct proofs using ProofPower HOL, which serve the dual purpose of designing the SPaDE software and later, transferred into SPaDE native repositories for ongoing reflexive self improvement.

### Parallel Autonomous Agentic Development

The administrative documentation must be adapted to support a development process in which multiple autonomous agents can operate in parallel, each contributing to different aspects of the project.
This mainly concerns the documentation of tasks so that each agent is clear about what it is to achieve, and other agents are able to assess whether their outputs achieve the required objectives.

## Near Term Priorities for Administrative Work

## Regularly Scheduled Tasks

Some administrative tasks run unattended on a recurring schedule, using local agentic tooling on project compute resources, under the same two-stage discipline as interactive tasks: the scheduled run produces candidate output and opens a draft pull request, and a human maintainer reviews and curates before any substantive change is landed.

There will probably be more than one way of scheduling work for autonomous execution, so the present example should be seen as illustrative rather than prescriptive.
It use a cron job on the spark to invoke grok build using a local LLM.
As and when scheduling work for the local LLM becomes possible from github, that might become the preferred method.

- **Monthly glossary candidate discovery** ([amtd005](amtd005.md), Stage 1 of [ampd007](ampd007.md)).
  Runs on the first day of each month at 09:30 from a cron entry on the Spark workstation (`~/bin/glossary-stage1.sh`, which invokes the local model headlessly with the task prompt in `~/bin/glossary-stage1-prompt.md`).
  The job scans the repository for candidate new glossary terms and opens a draft pull request titled "Glossary candidates YYYY-MM" containing only the candidate list (`reviews/YYYYMMDD-HHMM-copilot-glossary-candidates.yaml`); it makes no glossary edits and does not run the linking tool.
  Stage 2 (curation of the candidate list, glossary edits, hyperlink augmentation) proceeds manually once the maintainer has reviewed the draft PR.
  Run logs are kept in `~/logs/glossary-stage1-*.log`. If the machine is unavailable when the job is due, that month's run is skipped; the job may also be triggered manually at any time.
