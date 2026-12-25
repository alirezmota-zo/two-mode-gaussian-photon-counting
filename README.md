# What local photon counting reveals about two-mode Gaussian entanglement

**Identifiability, minimal resources and sharp adaptive rates**

Ali Reza Motavalli, independent researcher. Unrefereed preprint, 24 December 2026.

The paper gives exact local measurement identifiability and impossibility results for centered two-mode Gaussian states, a six-setting single-squeezer protocol, a calibrated adaptive minimax phase boundary, and sharp parity-quotient covariance rates. It distinguishes analytic proof, Lean covariance/probability verification, and synthetic numerical validation.

- [Manuscript PDF](manuscript/Two-Mode-Gaussian-Photon-Counting.pdf) and [TeX source](manuscript/Two-Mode-Gaussian-Photon-Counting.tex)
- [Verification scope](verification/Verification-Scope.md) and [full replay receipt](verification/full-replay/receipt.json)
- [Numerical reproducibility](numerical/README.md)

[Academic landing page and searchable PDF](https://alirezmota-zo.github.io/two-mode-gaussian-photon-counting/)

## Reproducibility archive

The complete exact 1,126-file release (including the Lean sources, raw verification logs and synthetic records) is attached to the [archived release](https://github.com/alirezmota-zo/two-mode-gaussian-photon-counting/releases/tag/v1.0.0). Download and extract the ZIP before running the command below. The PDF and core source files are also browsable here.

## Verification
Lean 4.34.1, mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`. With pinned Lean binaries on PATH and pinned existing mathlib and dependency build-library directories on LEAN_PATH (no project libraries), run from the extracted archive root:

```sh
python3 verification/replay_manifest_private.py --source lean --manifest verification/manifest.json --output fresh-replay --jobs 8
```

The independent full replay completed 211 source compilations and native kernel replays, with 538 matched standard-axiom queries. See the raw logs, including a nonfatal compiler diagnostic disclosed in the scope document. The complete Fock-space/Born/PPT dictionary and specified analytic compositions are not formalized. Targeted literature search is not proof of priority. No human peer review or physical laboratory experiment is claimed.

## Contributions and AI use
Ali Reza Motavalli directed the research scope. OpenAI ChatGPT contributed to mathematical development, formalization, computations, literature review and drafting; Google Gemini contributed mathematical reasoning and critique.
