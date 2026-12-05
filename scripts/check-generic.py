#!/usr/bin/env python3
"""Fail if SKILL.md contains project-specific material.

Why this exists
---------------
`SKILL.md` is a *generic* Lean 4 skill, read by every project on this machine.
It must never be the place a particular project's data ends up. That has
happened and been repaired by hand more than once (2026-11-29: fourteen
worked examples were written in one project's declaration names; a rename in
that project would have made the generic skill silently false, and no build
anywhere reads this file).

The distinction this enforces
-----------------------------
* **Provenance is allowed.** "Measured 2026-11-15" names when a fact was
  measured. A citation a reader can verify at its source is fine.
* **Subject is not.** A project's declaration, type, module or repository must
  never be the *subject* of an example, a code block, or an illustrative
  snippet. Write the shape, not the instance: `structure S where apply : α → β`,
  `def f`, "opens with `let` … `if`".

Usage
-----
    python3 scripts/check-generic.py          # exit 1 on violation
    python3 scripts/check-generic.py -v       # also print line numbers

Add a token to DENY when a new project leaks in. Keep the list lowercase and
exact; it is matched case-sensitively as a whole identifier where it can be.
"""
import re
import sys

PATH = "SKILL.md"

# Identifiers that exist only because of one particular project. Add to this
# list when you find a leak; the point is that the list grows, so the same
# project cannot leak twice.
DENY = [
    # repository / change names
    "lean-codec", "lean-basen", "lean-ip", "lean-text",
    "basen-radix", "basen-varint", "basen-uppercase", "basen-consumer",
    "basen-nat", "basen-rfc", "basen-uniform", "basen-prepass",
    "codec-audit", "codec-drift", "codec-gate", "codec-consumer",
    "codec-review", "codec-decodeone", "codec-normal-form", "codec-remediation",
    "codec-paper", "docs-truth", "lean-notes", "lean-nix-flake",
    # project namespaces / types
    "BaseN", "RadixCodec", "RadixAlphabets", "ServesDigits", "IsRadix",
    # project declarations
    "trimFor", "isCanonical", "isDigitsOnly", "isNumeral", "isZeroSpelling",
    "upperByte", "upperBytes", "normF", "numeralIso", "numeralText",
    "bitBlockApply", "bitBlockIso", "hexBlockApply", "hexBlockIso",
    "b64BlockApply", "b64BlockUnapply", "b32BlockApply", "b32BlockDecode",
    "relRepeat", "relSepBy", "relMany", "decodeRepeat", "encodeRepeat",
    "decodeFull", "decodeFullB32", "decodeFullB64", "decodeHexFold",
    "decodeB32Fold", "packedCands", "digVal", "bitVal", "valToB64",
    "hexToNibble", "varintValue", "varintValueAt", "varintRun",
    "ConsumesByte", "Productive", "TotalFirst", "RelAligned", "LengthDet",
    "isBareProj", "gatedNames", "generatedAuxAllowlist", "headerNumbers",
    "propProjections", "derivedDefPatterns", "definitionSurfaceAllowlist",
    # the numeral layer, added 2026-12-04 after a session's digit-count lemma
    # landed: these are what a leak of that layer would be spelled with. The
    # names are only *partly* project-specific (`ofNat`/`toNat` are common in
    # numeric libraries), but an entry that uses them is about this layer, so
    # the shape must be rewritten rather than the token allowed.
    "natDigits", "natVal", "digitVal", "readNumeral", "readNumeralDigits",
    "readNumeralNat", "isNumeralSpelling", "isReduced",
    "ofNat_ne_nil", "natDigits_length_le",
    # the case-folding / hex layer. These leaked on 2026-12-04 -- a session wrote
    # `hexField` and `Codec.Iso` into a struct-`show` note, and the checker could
    # not see either because neither token was listed. The lesson the file already
    # records is that a leak the checker cannot see reads as clean; so the token a
    # future entry is likely to reach for goes in DENY, not just the one that leaked.
    "hexField", "hexFieldUnapply", "hexStrict", "hexdig", "hexByte",
    "hexVal", "upperNormalizer", "fieldNormal", "mapInput", "ofPartial",
]

# Names that are generic Lean/FP vocabulary even though a project also uses
# them. Matched as whole words; listed here so the DENY regex can stay simple
# and so the reason is recorded rather than the exception being silent.
ALLOW_WORDS = {
    "Codec",
                 # own `Data.Codec`; not a claim about any Lean repository
    "Rel",
    "Normal",
    "Iso",
    "Suffix", "suffix",
    "Bytes",
}

# Lines matching these are provenance or generic prose, not project data.
PROVENANCE = re.compile(
    r"Measured\s+\d{4}-\d\d-\d\d"          # "Measured 2026-11-15."
    r"|\bmeasured \d{4}-\d\d-\d\d"          # "measured 2026-11-15"
    r"|^\s*#",                              # headings
)


def violations(text):
    """Yield (lineno, line, token) for each project-specific hit."""
    # Build one alternation, longest-first so `decodeFullB32` wins over `decodeFull`.
    tokens = sorted(set(DENY), key=len, reverse=True)
    pat = re.compile(
        r"(?<![A-Za-z0-9_])(" + "|".join(re.escape(t) for t in tokens) + r")(?![A-Za-z0-9_])"
    )
    for i, line in enumerate(text.split("\n"), 1):
        if PROVENANCE.search(line):
            continue
        # Strip inline code spans and then test; a project name in *prose* prose
        # is also a leak, but a name inside a fenced block is the main one.
        for m in pat.finditer(line):
            tok = m.group(1)
            if tok in ALLOW_WORDS:
                continue
            yield i, line, tok


def main(argv):
    verbose = "-v" in argv or "--verbose" in argv
    try:
        text = open(PATH, encoding="utf-8").read()
    except FileNotFoundError:
        print(f"{PATH} not found; run from the repository root", file=sys.stderr)
        return 2

    hits = list(violations(text))
    if not hits:
        print(f"{PATH}: no project-specific identifiers ({len(DENY)} denied tokens)")
        return 0

    print(f"{PATH}: {len(hits)} project-specific hit(s) — this file is generic.")
    print("Rewrite as the shape, not the instance. If the instance is the point,")
    print("the entry belongs in that project's own notes, not here.\n")
    seen = set()
    for lineno, line, tok in hits:
        if not verbose and tok in seen:
            continue
        seen.add(tok)
        print(f"  {lineno:5d}  {tok:24s}  {line.strip()[:110]}")
    if verbose:
        print(f"\n{len(seen)} distinct token(s)")
    return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
