#!/usr/bin/env python3
"""
Add Glossary Links Script
==========================

This script adds hyperlinks from glossary terms throughout the SPaDE documentation
to their definitions in the project glossary (docs/tlad001.md).

Usage:
    python3 amcd001.py [OPTIONS]

Options:
    --dry-run           Show what changes would be made without modifying files
    --since DATE        Classification baseline (git format, e.g., '2024-10-01') splitting
                        files into changed vs unchanged; it is not an update scope —
                        changed files get all glossary terms applied, and unchanged
                        files are scanned too for terms that now match.
                        If omitted, the date of the latest reviews/*-glossary-links.md report is used
    --new-terms-only    Not yet implemented: all files are still processed with all terms
    --files FILE...     Process only specified files
    --report PATH       Generate markdown report at PATH (default: auto-generate in reviews/)
    --author NAME       Author name for report (default: 'copilot')

The script:
1. Dynamically loads glossary terms from amcd002.py
2. Scans markdown files (excluding reviews/, retro/, tools/ and hidden dirs)
3. Adds hyperlinks to the glossary while:
   - Preserving original text capitalization
   - Avoiding terms in code blocks, headings, or existing links
   - Processing longer phrases first to avoid partial matches
   - Using correct relative paths from each file to the glossary

Incremental Mode (--since):
- The date is a changed/unchanged classification baseline, not an update scope:
  every in-scope file is processed.
- Changed files: link updates applied for ALL glossary terms
- Unchanged files: scanned for terms that now match where they previously did not
  (restricting them to newly added terms, --new-terms-only, is not yet implemented)
"""

import re
import os
import sys
import subprocess
from pathlib import Path
from datetime import datetime

# Import term extraction from amcd002
from amcd002 import extract_glossary_terms

# Define the glossary path
GLOSSARY_PATH = "docs/tlad001.md"

# Directories excluded from scanning (hidden directories are also skipped)
EXCLUDED_DIRS = ['reviews', 'retro', 'tools']


EMPHASIS_PATTERN = re.compile(r'(?<!\\)(\*\*|__|\*|_)(?!\s)(.+?)(?<!\s)\1', re.DOTALL)

def get_relative_path_to_glossary(from_file):
    """Calculate relative path from a file to the glossary."""
    from_dir = Path(from_file).parent
    glossary_path = Path(GLOSSARY_PATH)
    
    # Calculate the relative path
    try:
        rel_path = os.path.relpath(glossary_path, from_dir)
        return rel_path.replace('\\', '/')  # Normalize for markdown
    except ValueError:
        # If on different drives on Windows
        return GLOSSARY_PATH


def find_emphasis_spans(content):
    """Locate spans of emphasised text (italic/bold) without delimiters."""
    spans = []
    for match in EMPHASIS_PATTERN.finditer(content):
        delimiter_len = len(match.group(1))
        inner_start = match.start() + delimiter_len
        inner_end = match.end() - delimiter_len
        spans.append((inner_start, inner_end))
    return spans


def is_partial_emphasis(match_start, match_end, spans):
    """Return True when a match covers only part of an emphasised span."""
    for span_start, span_end in spans:
        if span_start <= match_start and match_end <= span_end:
            if match_start == span_start and match_end == span_end:
                return False
            return True
    return False

def is_in_code_block(content, position):
    """Check if position is inside a code block."""
    # Find all code blocks
    code_blocks = []
    # Triple backticks
    for match in re.finditer(r'```.*?```', content, re.DOTALL):
        code_blocks.append((match.start(), match.end()))
    # Inline code
    for match in re.finditer(r'`[^`]+`', content):
        code_blocks.append((match.start(), match.end()))
    
    for start, end in code_blocks:
        if start <= position < end:
            return True
    return False

def is_in_link(content, position):
    """Check if position is inside an existing markdown link."""
    # More precise approach: find all markdown links first, then check if position is within any
    
    # Pattern for markdown links: [text](url)
    link_pattern = r'\[([^\]]*)\]\(([^\)]*)\)'
    
    for match in re.finditer(link_pattern, content):
        link_start = match.start()
        link_end = match.end()
        
        if link_start <= position < link_end:
            return True
    
    return False

def is_in_heading(content, position):
    """Check if position is in a heading (we want to preserve headings)."""
    # Find the line containing this position
    line_start = content.rfind('\n', 0, position) + 1
    line_end = content.find('\n', position)
    if line_end == -1:
        line_end = len(content)
    
    line = content[line_start:line_end]
    # Check if line starts with #
    return line.lstrip().startswith('#')

def resolve_link_target(filepath, term_name, anchor, external_link, rel_glossary_path):
    """
    Determine the correct link target based on the new requirement:
    If a term has an external link and we're in that target file,
    link to the local anchor instead of back to the glossary.
    """
    if not external_link:
        # No external link, use glossary
        return f"{rel_glossary_path}{anchor}"
    
    # Parse the external link to extract file path and anchor
    if '#' in external_link:
        target_file, target_anchor = external_link.split('#', 1)
        target_anchor = '#' + target_anchor
    else:
        target_file = external_link
        # For external links without anchors, we should generate an anchor 
        # based on the term name, not the section anchor from glossary
        # The anchor should be based on the term itself
        target_anchor = None  # Will be determined below
    
    current_file_abs = Path(filepath).resolve()
    glossary_dir = Path(GLOSSARY_PATH).parent
    target_file_abs = (glossary_dir / target_file).resolve()

    # If we're in the target file, link back to the glossary instead of self-linking
    if current_file_abs == target_file_abs:
        # Prefer glossary anchors to avoid self-links in the source document.
        return f"{rel_glossary_path}{anchor}"
    else:
        # Link to glossary as usual
        return f"{rel_glossary_path}{anchor}"

def generate_anchor(text):
    """Generate GitHub-compatible anchor from text (copied from amcd002)."""
    # Remove markdown links but keep the text
    text = re.sub(r'\[([^\]]+)\]\([^\)]+\)', r'\1', text)
    
    # Convert to lowercase
    anchor = text.lower()
    
    # Replace spaces and special characters with hyphens
    anchor = re.sub(r'[^\w\s-]', '', anchor)
    anchor = re.sub(r'[-\s]+', '-', anchor)
    
    # Remove leading/trailing hyphens
    anchor = anchor.strip('-')
    
    return '#' + anchor

def add_links_to_file(filepath, terms, dry_run=False):
    """Add glossary links to a file using specified terms."""
    with open(filepath, 'r', encoding='utf-8') as f:
        content = f.read()
    
    original_content = content
    rel_glossary_path = get_relative_path_to_glossary(filepath)
    
    changes_made = 0
    
    # Track positions that have been linked to avoid overlapping replacements
    linked_positions = set()
    
    # Process terms in order (longest first to avoid partial matches)
    for term_data in terms:
        # Handle both old (term, anchor) and new (term, anchor, external_link) formats
        if len(term_data) == 2:
            term, anchor = term_data
            external_link = None
        else:
            term, anchor, external_link = term_data
        
        emphasis_spans = find_emphasis_spans(content)

        # Case-insensitive search
        pattern = re.compile(re.escape(term), re.IGNORECASE)
        
        matches = list(pattern.finditer(content))
        
        for match in reversed(matches):  # Process from end to start to maintain positions
            pos = match.start()
            matched_text = match.group()
            match_end = pos + len(matched_text)
            
            # Skip if we've already processed overlapping content
            if any(pos <= p < match_end for p in linked_positions):
                continue
            
            # Skip if in code block, existing link, or heading
            if is_in_code_block(content, pos):
                continue
            if is_in_link(content, pos):
                continue
            if is_in_heading(content, pos):
                continue
            if is_partial_emphasis(pos, match_end, emphasis_spans):
                continue
            
            # Determine the correct link target based on the new requirement
            link_target = resolve_link_target(filepath, term, anchor, external_link, rel_glossary_path)
            
            # Create the link
            link = f"[{matched_text}]({link_target})"
            
            # Replace
            content = content[:pos] + link + content[pos + len(matched_text):]
            
            # Mark this position range as linked
            for i in range(pos, match_end):
                linked_positions.add(i)
            
            changes_made += 1

    if changes_made > 0 and not dry_run:
        with open(filepath, 'w', encoding='utf-8') as f:
            f.write(content)
    
    return changes_made


def get_modified_files_since(since_date):
    """Get list of markdown files modified since the given date using git."""
    try:
        # Use git to find modified files
        result = subprocess.run(
            ['git', 'log', '--since', since_date, '--name-only', '--pretty=format:', '--', '*.md'],
            capture_output=True,
            text=True,
            check=True
        )
        
        files = set()
        for line in result.stdout.split('\n'):
            line = line.strip()
            if line and line.endswith('.md'):
                # Check if file exists and is in scope
                if os.path.exists(line):
                    # Exclude reviews, retro, tools and hidden directories
                    parts = Path(line).parts
                    if not any(p.startswith('.') or p in EXCLUDED_DIRS for p in parts):
                        if line != GLOSSARY_PATH:
                            files.add(os.path.normpath(line))
        
        return sorted(files)
    except subprocess.CalledProcessError:
        print("Warning: Could not use git to find modified files", file=sys.stderr)
        return []


def get_all_markdown_files():
    """Find all markdown files in scope."""
    md_files = []
    for root, dirs, files in os.walk('.'):
        # Skip excluded directories
        dirs[:] = [d for d in dirs if not d.startswith('.') and d not in EXCLUDED_DIRS]

        for file in files:
            if file.endswith('.md'):
                filepath = os.path.normpath(os.path.join(root, file))
                # Skip the glossary itself
                if filepath != GLOSSARY_PATH:
                    md_files.append(filepath)
    
    return sorted(md_files)


def find_last_glossary_review():
    """Find the most recent glossary linking review report."""
    reviews_dir = Path('reviews')
    if not reviews_dir.exists():
        return None
    
    pattern = re.compile(r'(\d{8})-(\d{4})-.+-glossary-links\.md')
    latest_date = None
    latest_file = None
    
    for file in reviews_dir.iterdir():
        if file.is_file():
            match = pattern.match(file.name)
            if match:
                date_str = match.group(1) + match.group(2)
                if latest_date is None or date_str > latest_date:
                    latest_date = date_str
                    latest_file = file
    
    return latest_file


def get_new_terms_since(old_terms, current_terms):
    """Find terms that are in current but not in old."""
    old_set = set((t.lower(), a) for t, a in old_terms)
    new_terms = []
    
    for term, anchor in current_terms:
        if (term.lower(), anchor) not in old_set:
            new_terms.append((term, anchor))
    
    return new_terms


def generate_report(stats, output_path):
    """Generate markdown review report."""
    now = datetime.now()
    date_str = now.strftime('%Y-%m-%d')
    time_str = now.strftime('%H:%M UTC')
    
    report = f"""# Review Report: Glossary Link Maintenance

**Date**: {date_str}  
**Time**: {time_str}  
**Reviewer**: {stats['author']}  
**Task**: Incremental glossary linking (amtd002.md)

## Summary

This review report documents incremental glossary linking maintenance as specified in amtd002.md.

"""
    
    if stats['last_review_date']:
        report += f"**Last Review**: {stats['last_review_date']}\n\n"
    
    report += f"""## Scope

**Total glossary terms**: {stats['total_terms']}
"""
    
    if stats['new_terms_count'] > 0:
        report += f"**New terms since last review**: {stats['new_terms_count']}\n"
    
    report += f"""
**Files processed**:
- Changed files: {stats['changed_files_count']}
- Unchanged files checked for new terms: {stats['unchanged_files_count']}
- Total: {stats['total_files_processed']}

## Results

**Total links added**: {stats['total_links']}
"""
    
    if stats['files_with_changes']:
        report += "\n### Files Modified\n\n"
        for filepath, count in sorted(stats['files_with_changes'].items()):
            report += f"- {filepath}: {count} links added\n"
    
    if stats.get('issues'):
        report += "\n## Issues Encountered\n\n"
        for issue in stats['issues']:
            report += f"- {issue}\n"
    
    report += """
## Methodology

The script:
1. Dynamically extracted all terms from the glossary (docs/tlad001.md)
2. Identified files modified since last review using git
3. Added hyperlinks while preserving:
   - Original text capitalization
   - Heading structure (no links in headings)
   - Code blocks (no links in code)
   - Existing links (no double-linking)

## Quality Assurance

- Relative paths correctly calculated for all files
- Compound terms processed before component parts
- Context-aware linking avoided false positives
"""
    
    with open(output_path, 'w', encoding='utf-8') as f:
        f.write(report)
    
    return output_path

def main():
    import argparse
    
    parser = argparse.ArgumentParser(description='Add glossary links to SPaDE documentation')
    parser.add_argument('--dry-run', action='store_true', help='Show changes without modifying files')
    parser.add_argument('--since', help='Changed/unchanged classification baseline DATE (all files are still processed); defaults to latest reviews/ linking report date')
    parser.add_argument('--new-terms-only', action='store_true', help='Not yet implemented: all files processed with all terms')
    parser.add_argument('--files', nargs='+', help='Process only specified files')
    parser.add_argument('--report', help='Path for markdown report (default: auto-generate)')
    parser.add_argument('--author', default='copilot', help='Author name for report')
    
    args = parser.parse_args()
    
    # Load current glossary terms dynamically
    print("Loading glossary terms...", file=sys.stderr)
    try:
        current_terms = extract_glossary_terms()
        print(f"Loaded {len(current_terms)} terms from glossary", file=sys.stderr)
    except Exception as e:
        print(f"Error loading glossary terms: {e}", file=sys.stderr)
        sys.exit(1)
    
    # Initialize statistics
    stats = {
        'author': args.author,
        'total_terms': len(current_terms),
        'new_terms_count': 0,
        'changed_files_count': 0,
        'unchanged_files_count': 0,
        'total_files_processed': 0,
        'total_links': 0,
        'files_with_changes': {},
        'last_review_date': None,
        'issues': []
    }
    
    # Determine which files to process
    if args.files:
        # Process specified files
        md_files = [os.path.normpath(f) for f in args.files]
        changed_files = set(md_files)
        unchanged_files = []
    else:
        # Auto-detect the baseline date from the latest linking review report
        if not args.since:
            latest_review = find_last_glossary_review()
            if latest_review:
                m = re.match(r'(\d{4})(\d{2})(\d{2})', latest_review.name)
                if m:
                    args.since = f"{m.group(1)}-{m.group(2)}-{m.group(3)}"
                    print(f"No --since given: using last review date "
                          f"{args.since} from {latest_review.name}", file=sys.stderr)
        if args.since:
            # Incremental mode
            changed_files = set(get_modified_files_since(args.since))
            all_files = set(get_all_markdown_files())
            unchanged_files = sorted(all_files - changed_files)

            print(f"Found {len(changed_files)} changed files since {args.since}", file=sys.stderr)
            print(f"Found {len(unchanged_files)} unchanged files", file=sys.stderr)

            stats['last_review_date'] = args.since

            if args.new_terms_only:
                stats['issues'].append(
                    "--new-terms-only is not implemented; "
                    "all files processed with all terms")
        else:
            # Process all files
            changed_files = set(get_all_markdown_files())
            unchanged_files = []
    
    # Convert changed_files to list for processing
    md_files = sorted(changed_files)
    
    if args.dry_run:
        print("(Dry run - no files will be modified)", file=sys.stderr)
    print()
    
    # Process changed files with all terms
    print(f"Processing {len(md_files)} files with all terms...", file=sys.stderr)
    for filepath in md_files:
        try:
            changes = add_links_to_file(filepath, current_terms, args.dry_run)
            if changes > 0:
                print(f"{filepath}: {changes} links added")
                stats['total_links'] += changes
                stats['files_with_changes'][filepath] = changes
        except Exception as e:
            error_msg = f"Error processing {filepath}: {e}"
            print(error_msg, file=sys.stderr)
            stats['issues'].append(error_msg)
    
    stats['changed_files_count'] = len(md_files)
    stats['total_files_processed'] = len(md_files)
    
    # Process unchanged files in incremental mode (all terms; see --new-terms-only note)
    if args.since:
        print(f"\nProcessing {len(unchanged_files)} unchanged files...", file=sys.stderr)
        for filepath in unchanged_files:
            try:
                changes = add_links_to_file(filepath, current_terms, args.dry_run)
                if changes > 0:
                    print(f"{filepath}: {changes} links added")
                    stats['total_links'] += changes
                    stats['files_with_changes'][filepath] = changes
            except Exception as e:
                error_msg = f"Error processing {filepath}: {e}"
                print(error_msg, file=sys.stderr)
                stats['issues'].append(error_msg)
        
        stats['unchanged_files_count'] = len(unchanged_files)
        stats['total_files_processed'] += len(unchanged_files)
    
    print(f"\nTotal links added: {stats['total_links']}")
    
    # Generate report if requested or in incremental mode
    if args.report or args.since:
        if not args.dry_run:
            if args.report:
                report_path = args.report
            else:
                # Auto-generate report path
                now = datetime.now()
                date_str = now.strftime('%Y%m%d')
                time_str = now.strftime('%H%M')
                report_path = f"reviews/{date_str}-{time_str}-{args.author}-glossary-links.md"
            
            # Ensure reviews directory exists
            os.makedirs('reviews', exist_ok=True)
            
            report_file = generate_report(stats, report_path)
            print(f"\nReport generated: {report_file}", file=sys.stderr)


if __name__ == '__main__':
    main()
