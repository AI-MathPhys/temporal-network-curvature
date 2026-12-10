# Release checklist

## Required before the first public push

- [ ] Replace every `OWNER/REPOSITORY` placeholder in `README.md`.
- [ ] Initialize or restore the intended Git history and add the GitHub remote.
- [ ] Confirm the repository name used by badges and Pages.
- [ ] Confirm author, affiliation, email, and preferred citation metadata.
- [ ] Confirm MIT licensing for Lean source and CC BY 4.0 for `Paper/`.

## Verification and release

- [ ] Run the doc-gen4 build on Linux or install Visual C++ development
      headers locally. The current Windows validation reached C compilation but
      was blocked by missing `vcruntime.h`; GitHub's Ubuntu runner supplies `cc`.
- [ ] Test from a clean clone with `lake exe cache get` and `lake build --wfail`.
- [ ] Confirm the Lean verification workflow passes, including `leanchecker`
      and `nanoda` with `sorry` disallowed.
- [ ] Enable GitHub Pages with **Source: GitHub Actions** in repository settings.
- [ ] Confirm the Pages documentation workflow deploys successfully.
- [ ] Check `CITATION.cff` on GitHub and add a DOI only if one is assigned.
- [ ] Record the manuscript and supplement version or commit.
- [ ] Create an annotated release tag such as `v0.1.0`.
- [ ] Attach a source archive generated from the tagged commit.
- [ ] Submit the public package URL to Reservoir.
- [ ] Record Reservoir acceptance; do not mark this item before acceptance.
