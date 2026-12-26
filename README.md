# What local photon counting reveals about two-mode Gaussian entanglement

**Lean supplement of 27 December 2026.** [Thermal probes and equal joint count laws](formal/2026-12-27/README.md) gives the exact assumptions, conclusions and replay instructions. The manuscript and its archived proof files are unchanged.

**Identifiability, minimal resources and sharp adaptive rates**

Ali Reza Motavalli, independent researcher. Unrefereed preprint, 24 December 2026. Revised 26 December 2026.

The paper gives exact local measurement identifiability and impossibility results for centered two-mode Gaussian states, a six-setting single-squeezer protocol, a calibrated adaptive minimax phase boundary, and sharp parity-quotient covariance rates. It distinguishes analytic proof, Lean covariance/probability verification, and synthetic numerical validation.

- [Manuscript PDF](manuscript/Two-Mode-Gaussian-Photon-Counting.pdf) and [TeX source](manuscript/Two-Mode-Gaussian-Photon-Counting.tex)
- [Verification scope](verification/Verification-Scope.md) and [full replay receipt](verification/full-replay/receipt.json)
- [Numerical reproducibility](numerical/README.md)

[Academic landing page and searchable PDF](https://alirezmota-zo.github.io/two-mode-gaussian-photon-counting/)

## Reproducibility archive

Extract the [revision archive](Two-Mode-Gaussian-reproducibility.zip) before running the command below. Its Lean sources, logs and synthetic records come from the [original public release](https://github.com/alirezmota-zo/two-mode-gaussian-photon-counting/releases/tag/v1.0.0). The revision includes the updated PDF and typesetting sources.

## Verification
Lean 4.34.1, mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`. With pinned Lean binaries on PATH and pinned existing mathlib and dependency build-library directories on LEAN_PATH (no project libraries), run from the extracted archive root:

```sh
python3 verification/replay_manifest_private.py --source lean --manifest verification/manifest.json --output fresh-replay --jobs 8
```

The original full replay recorded 211 source compilations and native kernel replays, with 538 matched standard-axiom queries. See the raw logs, including a nonfatal compiler diagnostic disclosed in the scope document. The complete Fock-space/Born/PPT dictionary and specified analytic compositions are not formalized. No human peer review or physical laboratory experiment is claimed.

## Contributions and AI use
The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

OpenAI ChatGPT contributed to mathematical development, formalization, computations, literature review and drafting. In the original study, Google Gemini contributed mathematical reasoning and critique.

## Revision of 26 December 2026

[Banchi and Andersen, Appendix C](https://arxiv.org/pdf/2612.27128#page=10) give inequivalent mixed Gaussian states with the same complete joint count law. The two-mode construction here also separates strict PPT from NPT for each trace cap E > 4. The two-probe obstruction uses one common detector scale. The six-pair recovery protocol changes detector efficiency at one site.

The theorem statements and Lean sources are unchanged. The accompanying receipts document the original checks. The editorial revision was prepared with OpenAI Codex.

---

[Voluntary gifts](https://alirezmota-zo.github.io/donate)
