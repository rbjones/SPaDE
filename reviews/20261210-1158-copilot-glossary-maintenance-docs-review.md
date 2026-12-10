# Review: Glossary Maintenance Documentation (docs/admin)

**Date**: 2026-12-10 11:58 UTC
**Reviewer**: copilot
**Scope**: amms006.md, amms007.md, ampd007.md, amtd002–amtd005.md, amcd001–amcd003.py, README.md. Verified by running the scripts (dry-run only; working tree unchanged).

## Verdict

Not quite good to go. The augmentation procedure (ampd007) and the scripts largely work, but amms006 is stale, the amms007/ampd007 authority is contradictory, and `amcd001.py --since` — the mode the incremental procedures depend on — double-processes files and its `--new-terms-only` option is unimplemented.

## Findings

### 1. amms006.md (Glossary Link Maintenance) is out of date

Last edited 2025-10-26, before the dynamic-term rewrite of amcd001.py (commit 5e71df7, 2025-11-04).

- All command examples invoke `docs/admin/add_glossary_links.py`, which does not exist; the script is `docs/admin/amcd001.py`.
- "The script currently links the following 20 terms" and the "Updating the Script" section (edit the `TERMS` list) are obsolete: terms are now loaded dynamically via amcd002.py. The glossary currently yields 48 terms.
- Documents none of the options the other procedure docs rely on: `--since`, `--files`, `--report`, `--author`, `--new-terms-only`.

### 2. Conflicting authority: amms007 vs ampd007

- README lists amms007 as "Glossary Augmentation Procedure (historic, pro-tem)" [sic: "pro tem"] and ampd007 as the live procedure of the same title.
- But amtd003 says "The procedure for glossary augmentation is defined in amms007.md", and amtd005 cites amms007 as the "authoritative workflow". amtd004 also references amms007.
- Fix: point amtd003/amtd005 (and amtd004's background) at ampd007, or add an explicit supersession note to amms007.

### 3. amcd001.py `--since` defect (affects amtd002 and ampd007 Stage 2 step 3)

- `get_all_markdown_files()` yields paths prefixed `./`; `get_modified_files_since()` returns git-relative paths without it. The changed-minus-all set difference therefore never matches, so in `--since` mode every file is processed twice (changed pass + "unchanged" pass). Evidence: `--dry-run` full scan reports 1632 links; `--dry-run --since 2025-11-04` reports 3251 on an identical clean tree — an incremental superset cannot legitimately exceed the full scan.
- `--new-terms-only` is a stub: the code comments "For now, process all unchanged files with all terms" and records an issue string, contradicting both the script's own usage text and amtd002's unchanged-files policy (check only new terms).
- `find_last_glossary_review()` is defined but never called, so the "identify last review date" step of amtd002 must be done by hand.

### 4. Scope mismatch (minor)

ampd007/amms007 exclude the `tools/` directory; amcd001.py excludes only `reviews/`, `retro/` and hidden directories. No `tools/` exists yet, so this is latent rather than active.

### 5. What checks out

- docs/tlad001.md exists; amcd002.py extracts 48 terms (incl. external-link entries) as documented; amcd003.py runs and produces candidates with the flags ampd007 specifies.
- Report filenames referenced in the docs exist in `reviews/` (20251023 links report; Nov 2025 augmentation reports).
- Full-scan dry-run is non-destructive and idempotent in behaviour; README descriptions of amcd001–003 are accurate apart from the above.

## Recommendations (priority order)

1. Rewrite amms006 usage/updating sections to match amcd001.py's current interface (amcd001/amcd002 split, dynamic terms, incremental options).
2. Fix `--since` path normalisation in amcd001.py (normalise both sides, e.g. `os.path.normpath`) and either implement `--new-terms-only` or remove it from the docs and usage text.
3. Retire the amms007 references in amtd003/amtd005 in favour of ampd007; fix "pro-tem" typo in README.
4. Align the `tools/` exclusion between procedure docs and script (or drop it from the docs).

## Follow-up (same session)

Fixes applied per recommendations 1-4, except implementation of `--new-terms-only`
(documented as unimplemented):

- amcd001.py: path normalisation fixed (`os.path.normpath`); baseline auto-detected
  from the latest `reviews/*-glossary-links.md` report when `--since` is omitted
  (`find_last_review` now used); `tools/` excluded as per the procedures;
  `--new-terms-only` documented honestly (all terms checked — safe superset).
- amms006.md: rewritten to match the current amcd001.py/amcd002.py interface.
- amtd002.md: enhancement list updated to implemented status.
- amms007.md: marked superseded by ampd007.md; README and amtd003/004/005
  references redirected to ampd007.md.

Verified: `--dry-run` totals agree between auto-baseline and explicit `--since`
(1632 both, previously 3251 vs 1632 — the double-processing bug); working tree
unchanged by dry-runs.

Note: a further "pro-tem" typo remains in amms012.md and ampd012.md, outside
glossary scope; left untouched.

## Follow-up: response to PR review (2026-12-10, copilot)

Copilot's review of the resulting PR identified three wording inaccuracies,
all accepted and corrected:

1. `--since` is a changed/unchanged classification baseline, not an update
   scope: unchanged files are also scanned. Clarified in the `amcd001.py`
   docstring, option help and "Incremental Mode" note.
2. The extractor accepts `####` headings (sub-entry variations, e.g.
   `#### Deep Embedding` in `docs/tlad001.md`) and bold list items, not only
   `###` headings. Corrected in amms006.md (Glossary Terms, Adding New
   Glossary Terms, Troubleshooting).
3. amtd002.md Reporting item downgraded to partially implemented: report
   generation and baseline detection are implemented; comparison of results
   against previous reviews is not.
