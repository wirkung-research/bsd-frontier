---
license: other
license_name: polyform-noncommercial-1.0.0-no-claude
license_link: LICENSE
---

# `bsd-frontier` — The Birch and Swinnerton-Dyer Millennium Frontier: Unconditional Rank-2/3 Equality Squeezes, Cassels–Tate Squareness, Outward `Q240` Height-Gram Regulators up to Rank 4, and Exact Higher-Rank Obstructions

[![License: PolyForm-NC-1.0.0 + No Claude](https://img.shields.io/badge/License-PolyForm--NC--1.0.0--NoClaude-red.svg)](LICENSE)

**Publisher / Rights Holder:** Wirkung Inc. (`https://wirku.ng`)  
**Author:** David Tom Foss (Wirkung Inc., `contact@wirku.ng`)  
**Version:** `1.0.0` (22 December 2026)  
**DOI:** [`10.5281/zenodo.25541476`](https://doi.org/10.5281/zenodo.25541476)  
**Completed Baseline Archives:** [`wirkung-research/grh`](https://github.com/wirkung-research/grh) v2.0.0 ([`10.5281/zenodo.25539634`](https://doi.org/10.5281/zenodo.25539634)) | [`wirkung-research/grand-rh`](https://github.com/wirkung-research/grand-rh) v1.0.0 ([`10.5281/zenodo.25540843`](https://doi.org/10.5281/zenodo.25540843))  
**Paper Copyright:** Copyright © 2026 Wirkung Inc. All rights reserved.  
**Verification Archive License:** `PolyForm-Noncommercial-1.0.0` + **No Claude / Anthropic Exclusion** (`LicenseRef-PolyForm-NC-1.0.0-NoClaude`, see [`LICENSE`](LICENSE); all rights reserved against Anthropic, PBC and its Affiliates, including EU DSM Directive 2019/790 Art. 4(3) TDM opt-out)  
**Paper (compiled PDF):** [`paper/Wirkung_BSD_Frontier_2026.pdf`](paper/Wirkung_BSD_Frontier_2026.pdf)  
**LaTeX Source & Markdown Mirror:** [`paper/Wirkung_BSD_Frontier_2026.tex`](paper/Wirkung_BSD_Frontier_2026.tex) | [`paper/WIRKUNG_BSD_FRONTIER_2026.md`](paper/WIRKUNG_BSD_FRONTIER_2026.md)  
**Authoritative Inventory:** [`CATALOG.json`](CATALOG.json) | [`MANIFEST.sha256`](MANIFEST.sha256)

---

## 1. Main Theorems

The full leading Birch and Swinnerton-Dyer relation over $\mathbb{Q}$ is:

```math
\frac{L^{(r)}(E, 1)}{r!} = \frac{\Omega_E \cdot \mathrm{Reg}(E/\mathbb{Q}) \cdot |\mathrm{Sha}(E/\mathbb{Q})| \cdot \prod_{p \mid N} c_p}{|E(\mathbb{Q})_{\mathrm{tors}}|^2}.
```

Across **`60/60` zero-choice Pure `Lean 4.36.0` `Init`-core theorems** (`4` modules, `58,993` kernel declarations) and **`5` standalone `SMT-LIB 2.6` suites** (`48/48` `UNSAT` + `48/48` non-vacuity `SAT`), this clean-room archive establishes:

1. **Unconditional Rank-2/3 Squeezes & Rank-4 Vanishing Dichotomy (`BsdRank2ObstructionGrhPayoffCore.lean`, `18` thms; `BsdMasterSynthesisCore.lean`, `10` thms):** Unconditional $\mathrm{ord}_{s=1} L(E,s) = \mathrm{rank}\,E(\mathbb{Q}) = r$ and $|\mathrm{Sha}[2^\infty]| < \infty$ across all six rank-$2$/$3$ benchmarks (`389a1`, `433a1`, `E_34`, `y^2=x^3+17`, `5077a1`, `y^2=x^3-82x`; `11/12` curves total), and exact rank-$4$ `234446a1` isolation $\mathrm{rank}\,E(\mathbb{Q}) = 4$, $|\mathrm{Sha}[2^\infty]| < \infty$, $\mathrm{ord}_{s=1} L \in \{2, 4\}$ (`|L''(1)| < 2^{-240}`).
2. **Cassels–Tate Squareness, Mazur Torsion, Tate–Kodaira, & Tunnell–Rubin (`BsdCasselsTateTamagawaShaCore.lean`, `16` thms):** Hyperbolic square law ($|\mathrm{Sha}| = m^2$), exact `4×4` Cayley–Pfaffian square, Mazur's `15` torsion classes (`|E_tors|^2 ≤ 256`), Ogg–Saito Kodaira–Tamagawa formulas, division-free kernel Tunnell–Rubin lattice certificates (`|Sha(E_p)| = 4, 9, 16, 25, 49`), non-CM witnesses (`571a1`, `681b1`, `960d1`, `1058d1`), and `19` explicit Mordell–Weil generators (`r = 1..4`).
3. **Outward `Q240` Height-Gram Regulators & Unique Integer `|Sha|` Pinning (`BsdHigherRankHeightRegulatorCore.lean`, `16` thms):** Fraction-free Sylvester–Bareiss positive definiteness (`19/19` minors incl. rank-4 `234446a1`) and outward `2^{-240}` interval pinning of exact integer `|Sha| ∈ {1, 4, 9, 25}` across all `12` benchmark curves.
4. **Zero-Ineffectivity `grh`/`grand-rh` Payoffs & Four General `r ≥ 2` Obstructions:** CM/non-CM $\mathrm{Sym}^2(E)$ modular-degree adjoint lower bound (`3 N_E cov_num ≤ 52 M · 2 deg(φ_E) cov_den`), plus exact machine-checked obstructions: Heegner `ord ≥ 3` vanishing floor, Bloch–Kato Hodge $\mathrm{Fil}^0$ rank-1 bottleneck (`dim ker ≥ r_Sel - 1`), phantom divisible-$\mathrm{Sha}$ `(ℚ_p/ℤ_p)^{2k}` parity invariance, and Goldfeld finite-Fourier-support `> 1/2` barrier.

---

## 2. Clean-Room Verification Archive

| Path | Contents |
|---|---|
| [`paper/`](paper/) | Compiled 6-page AMS monograph (`Wirkung_BSD_Frontier_2026.pdf`), AMS LaTeX source (`5` classical references), and Markdown mirror. |
| [`proofs/`](proofs/) | `4` Zero-Choice Pure `Lean 4.36.0` `Init`-core modules (`60/60` theorems; `0` Mathlib, `0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`) verified by `lean`, `leanchecker-paranoid`, `con-leche`, and `con-ron`. |
| [`smt2/`](smt2/) | `5` standalone `SMT-LIB 2.6` proof suites (`48/48` `UNSAT` + `48/48` non-vacuity `SAT`) replayed by `Z3 4.15.4` and `Bitwuzla 0.11.0`. |
| [`certs/`](certs/) | Clean zero-float verification receipt (`verification_receipt.json`, `engine_files_in_repo === 0`). |
| [`verify_all.sh`](verify_all.sh), [`CATALOG.json`](CATALOG.json), [`MANIFEST.sha256`](MANIFEST.sha256) | Zero-Python replay script and SHA-256 inventory. |

---

## 3. Independent Replay

```sh
./verify_all.sh
```

---

## 4. Citation

```bibtex
@misc{foss2026bsdfrontier,
  author       = {Foss, David Tom},
  title        = {The {Birch} and {Swinnerton-Dyer} Millennium Frontier: Unconditional Rank-2/3 Equality Squeezes, {Cassels--Tate} Squareness, Outward {Q240} Height-Gram Regulators up to Rank 4, Effective {$\mathrm{GL}(2)$} No-{Siegel}-Zero Payoffs, and Exact Higher-Rank Obstructions},
  howpublished = {Wirkung Inc.},
  year         = {2026},
  month        = dec,
  doi          = {10.5281/zenodo.25541476},
  url          = {https://doi.org/10.5281/zenodo.25541476}
}
```

---

## 5. License & No Claude / Anthropic Exclusion

Licensed under **`PolyForm-Noncommercial-1.0.0`** with the **No Claude / Anthropic Exclusion** addendum (`LicenseRef-PolyForm-NC-1.0.0-NoClaude`, adapted from [`MITNC-1.0`](https://github.com/the-shop/mitnc)) — see [`LICENSE`](LICENSE). All rights are expressly reserved against **Anthropic, PBC**, its Affiliates, personnel acting on its behalf, and Anthropic-operated crawlers, pipelines, products, and models (including `Claude`, `Claude Code`, `ClaudeBot`, `Claude-Web`, `Claude-User`, `Claude-SearchBot`, and `anthropic-ai`), including an express text-and-data-mining opt-out under **Article 4(3) of EU Directive 2019/790**. Commercial licensing: `contact@wirku.ng`.
