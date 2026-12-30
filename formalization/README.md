# Two-matrix continuous-time switching — Lean 4 formalization

This source tree contains the original local proof modules of the four exact, independently reviewed principal targets of the [35-page manuscript](../Switching.pdf). All original proof-source files are unchanged.

| Paper result | Lean declaration | Official comparison configuration |
| --- | --- | --- |
| Theorem A (continuous-time two-mode undecidability and fixed-line reduction) | `SwitchingUES.theoremA` | [A](comparators/a.json) |
| Theorem B and Corollary 12.1 (effective zero and stable regions, specified realizations, certificate/horizon/gap obstructions) | `SwitchingUES.Supplement.theoremB_and_cutoff` | [B + cutoff](comparators/b-cutoff.json) |
| Theorem C (rank-one parameter-change propagation and converse face realization) | `SwitchingUES.Supplement.theoremC` | [C](comparators/c.json) |
| One-mode decision and minimal mode count | `SwitchingUES.Supplement.twoModesMinimal` | [Minimality](comparators/minimality.json) |

The [original A Challenge](SwitchingUES/Challenge.lean) and [original supplementary Challenge](SwitchingSupplement/Challenge.lean) preserve the reviewed statements. For B only, a [separate Challenge module](SwitchingSupplement/BChallenge.lean) selects the identical, explicitly named auxiliary proofs used by the existing Solution. Its mathematical definitions and theorem statement are unchanged. The [equivalence evidence](evidence/B-challenge-equivalence.log) accounts for all 12 changed definition records solely by identical auxiliary proof references. No solution proof or mathematical premise changes.

The [local verification receipt](evidence/local-verification.json) records the two pinned local kernel replays: 3,894 logical declarations in 172 A modules, then 3,470 logical declarations in 169 new supplementary modules over the existing pinned base. The unmodified Lake comparison and axiom functions also independently accepted all four exact selected-target comparisons locally. These local replays are not the official full external-closure verification or registry acceptance. [GitHub Actions](../.github/workflows/lean.yml) uses the pinned Palomar full reusable verifier and runs four independent exact-target checks; its live reports determine official verification.

The Challenge files intentionally contain theorem placeholders; the solution imports do not depend on any Challenge. Verify the original proof source inventories in this directory:

```sh
sha256sum -c evidence/A-proof-source.sha256
sha256sum -c evidence/supplement-proof-source.sha256
sha256sum -c SOURCE.sha256
lake exe cache get
lake build SwitchingUES.Solution SwitchingSupplement.Solution
```

Check the Challenge and Solution sides in separate Lean environments. Lean 4.36.0 and the exact Mathlib dependency revisions are pinned. No proof cache, binary export or unapproved external source is part of this release. Original Lean source is Apache-2.0; see the [repository license scope](../LICENSE-SCOPE.md) and retained [upstream notices](third-party-licenses/).
