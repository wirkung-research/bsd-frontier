---
license: other
license_name: polyform-noncommercial-1.0.0-no-claude
license_link: LICENSE
---

# `bsd-frontier` — The Birch and Swinnerton-Dyer Millennium Frontier (Parts I & II, `v2.0.0`)

[![License: PolyForm-NC-1.0.0 + No Claude](https://img.shields.io/badge/License-PolyForm--NC--1.0.0--NoClaude-red.svg)](LICENSE)

**Publisher / Rights Holder:** Wirkung Inc. (`https://wirku.ng`)  
**Author:** David Tom Foss (Wirkung Inc., `contact@wirku.ng`)  
**Version:** `2.0.0` (22 December 2026)  
**DOI:** [`10.5281/zenodo.25541967`](https://doi.org/10.5281/zenodo.25541967) (Concept DOI: [`10.5281/zenodo.25541475`](https://doi.org/10.5281/zenodo.25541475) | v1.0.0: [`10.5281/zenodo.25541476`](https://doi.org/10.5281/zenodo.25541476))  
**Completed Baseline Archives:** [`wirkung-research/grh`](https://github.com/wirkung-research/grh) v2.0.0 ([`10.5281/zenodo.25539634`](https://doi.org/10.5281/zenodo.25539634)) | [`wirkung-research/grand-rh`](https://github.com/wirkung-research/grand-rh) v1.0.0 ([`10.5281/zenodo.25540843`](https://doi.org/10.5281/zenodo.25540843))  
**Paper Copyright:** Copyright © 2026 Wirkung Inc. All rights reserved.  
**Verification Archive License:** `PolyForm-Noncommercial-1.0.0` + **No Claude / Anthropic Exclusion** (`LicenseRef-PolyForm-NC-1.0.0-NoClaude`, see [`LICENSE`](LICENSE); all rights reserved against Anthropic, PBC and its Affiliates, including EU DSM Directive 2019/790 Art. 4(3) TDM opt-out)  
**Papers (compiled PDFs):** [`paper/Wirkung_BSD_Frontier_Part2_2026.pdf`](paper/Wirkung_BSD_Frontier_Part2_2026.pdf) (Part II, `v2.0.0`) | [`paper/Wirkung_BSD_Frontier_2026.pdf`](paper/Wirkung_BSD_Frontier_2026.pdf) (Part I, `v1.0.0`)  
**LaTeX & Markdown Mirrors:** [`Part II TeX`](paper/Wirkung_BSD_Frontier_Part2_2026.tex) / [`Part II MD`](paper/WIRKUNG_BSD_FRONTIER_PART2_2026.md) | [`Part I TeX`](paper/Wirkung_BSD_Frontier_2026.tex) / [`Part I MD`](paper/WIRKUNG_BSD_FRONTIER_2026.md)  
**Authoritative Inventory:** [`CATALOG.json`](CATALOG.json) | [`MANIFEST.sha256`](MANIFEST.sha256)

---

## 1. Cumulative Results (`118/118` Lean Theorems, `96/96` SMT-LIB 2.6)

The full leading Birch and Swinnerton-Dyer relation over $\mathbb{Q}$ is:

```math
\frac{L^{(r)}(E, 1)}{r!} = \frac{\Omega_E \cdot \mathrm{Reg}(E/\mathbb{Q}) \cdot |\mathrm{Sha}(E/\mathbb{Q})| \cdot \prod_{p \mid N} c_p}{|E(\mathbb{Q})_{\mathrm{tors}}|^2}.
```

Across **`118/118` zero-choice Pure `Lean 4.36.0` `Init`-core theorems** (`8` modules: `60` Part I + `58` Part II) and **`10` standalone `SMT-LIB 2.6` suites** (`96/96` `UNSAT` + `96/96` non-vacuity `SAT`: `48` Part I + `48` Part II), this cumulative archive establishes:

### Part II (`v2.0.0` — New Unconditional Closures & Atomic Walls, `58` Lean + `48` SMT2)
1. **Unconditional Kato–Mazur $p$-Adic BSD & Direct $5$-Adic $|\mathrm{Sha}(1058d1)[5^\infty]| = 25$ Detection (`BsdV2PadicIwasawaKatoCore.lean`, `16` thms; `BsdV2MasterSynthesisCore.lean`, `10` thms):** Unconditional $\mathrm{ord}_{T=0} L_p(E,T) = \mathrm{rank}\,E(\mathbb{Q}) = r$ and $|\mathrm{Sha}(E/\mathbb{Q})[p^\infty]| < \infty$ whenever $L_p^{(r)}(E,1) \neq 0$, anomalous-prime Euler cancellation ($p = 5$ on `433a1`, `5077a1`, `234446a1`), and direct valuation extraction $v_5(L_5(1058d1, 1)) = 2 \implies |\mathrm{Sha}[5^\infty]| = 25$ (independently confirmed at $p = 7$).
2. **Schneider $\mathrm{Reg}_p \neq 0$ Through Rank $5$ & Outward `Q240` $5\times 5$ Regulator on `19047851a1` (`BsdV2PadicSchneiderRank5Core.lean`, `14` thms):** Division-free Hensel unit-root lifting, mod-$5^k$ MTT congruences (`389a1`, `433a1`, `571a1`, `681b1`, `1058d1`), `15`-pair Schneider $\mathrm{Reg}_p \neq 0$ census (`r = 2..5`), outward `Q240` `5×5` Sylvester–Bareiss positivity on minimal-conductor rank-`5` `19047851a1` ($\mathrm{Reg}_{\mathbb{R}} \approx 14.7905275701$, $|\mathrm{Sha}| = 1$, $\mathrm{Reg}_p \neq 0$ at $p \in \{5, 7, 11, 13\}$), and **unconditional $L(1) = L'(1) = L''(1) = 0$ on `19047851a1`** ($\mathrm{ord}_{s=1} L_{\mathbb{C}} \in \{3, 5\}$, $\mathrm{ord}_{T=0} L_p \ge 5$).
3. **Unconditional Twisted $2$-Division Field GRH ($\Delta_E > 0$) & Iwasawa $H^1_{\mathrm{Iw}}$ Rank-1 Collapse (`BsdV2EulerSystemGrhAnalyticCore.lean`, `18` thms):** Full unconditional Dedekind GRH and Bach $2(\log|\Delta|)^2$ prime generation bound for $\mathbb{Q}(E[2], \sqrt{d})$ across *every* quadratic twist $d \in \mathbb{Z}\setminus\{0\}$ whenever $\Delta_E > 0$ (via `grh` v2.0.0 + `grand-rh` v1.0.0 $N_c \le C_2$ descent), strip-positive Hadamard rank bound, Cassels $2$-isogeny $|\mathrm{Sha}(E')| = 4|\mathrm{Sha}(E)|$ transfer, kernel-verified $T(41) = 0$ on $E_{41}$, Iwasawa $\bigwedge^r_\Lambda H^1_{\mathrm{Iw}} = 0$ ($r \ge 2$), BDP / Darmon–Rotger vanishing barriers, explicit $\mathrm{GL}(2)$-GRH gates for Brumer/Heath-Brown/Young, and exact atomic higher-derivative equivalence $\mathrm{ord}_{s=1} L_{\mathbb{C}} = r \iff L^{(r-2)}_{\mathbb{C}}(E,1) = 0$ at ranks $4$ (`234446a1`) and $5$ (`19047851a1`).

### Part I (`v1.0.0` — Rank-2/3 Squeezes, Cassels–Tate, Tunnell–Rubin & `Q240`, `60` Lean + `48` SMT2)
- Unconditional $\mathrm{ord}_{s=1} L(E,s) = \mathrm{rank}\,E(\mathbb{Q}) = r$ and $|\mathrm{Sha}[2^\infty]| < \infty$ across all six rank-`2`/`3` benchmarks (`11/12` curves), rank-`4` `234446a1` isolation $\mathrm{ord}_{s=1} L \in \{2, 4\}$, Cassels–Tate $|\mathrm{Sha}| = m^2$, Mazur's `15` torsion classes, Ogg–Saito Kodaira–Tamagawa, division-free Tunnell–Rubin (`|Sha| = 4, 9, 16, 25, 49`), outward `Q240` integer `|Sha| ∈ {1, 4, 9, 25}` pinning, zero-ineffectivity $\mathrm{Sym}^2(E)$ modular-degree bound $3 N_E \mathrm{cov}_{\mathrm{num}} \le 52 M (2\deg(\varphi_E)\mathrm{cov}_{\mathrm{den}})$, and four general $r \ge 2$ obstructions.

---

## 2. Clean-Room Verification Archive

| Path | Contents |
|---|---|
| [`paper/`](paper/) | Compiled AMS monographs (`Wirkung_BSD_Frontier_Part2_2026.pdf`, `Wirkung_BSD_Frontier_2026.pdf`), LaTeX sources, and Markdown mirrors. |
| [`proofs/`](proofs/) | `8` Zero-Choice Pure `Lean 4.36.0` `Init`-core modules (`118/118` theorems: `4` v1 `60` thms + `4` v2 `58` thms; `0` Mathlib, `0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`) verified by `lean`, `leanchecker-paranoid`, `con-leche`, and `con-ron`. |
| [`smt2/`](smt2/) | `10` standalone `SMT-LIB 2.6` proof suites (`96/96` `UNSAT` + `96/96` non-vacuity `SAT`) replayed by `Z3 4.15.4` and `Bitwuzla 0.11.0`. |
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
@misc{foss2026bsdfrontierv2,
  author       = {Foss, David Tom},
  title        = {The {Birch} and {Swinnerton-Dyer} Millennium Frontier, Part~{II} (v2.0.0): {Kato--Mazur} $p$-Adic Closures, {Schneider} $\mathrm{Reg}_p \neq 0$ and {Q240} Regulators Through Rank~5, Unconditional Twisted 2-Division {GRH}, and Atomic Higher-Derivative Walls},
  howpublished = {Wirkung Inc.},
  year         = {2026},
  month        = dec,
  doi          = {10.5281/zenodo.25541967},
  url          = {https://doi.org/10.5281/zenodo.25541967}
}
```

---

## 5. License & No Claude / Anthropic Exclusion

Licensed under **`PolyForm-Noncommercial-1.0.0`** with the **No Claude / Anthropic Exclusion** addendum (`LicenseRef-PolyForm-NC-1.0.0-NoClaude`, adapted from [`MITNC-1.0`](https://github.com/the-shop/mitnc)) — see [`LICENSE`](LICENSE). All rights are expressly reserved against **Anthropic, PBC**, its Affiliates, personnel acting on its behalf, and Anthropic-operated crawlers, pipelines, products, and models (including `Claude`, `Claude Code`, `ClaudeBot`, `Claude-Web`, `Claude-User`, `Claude-SearchBot`, and `anthropic-ai`), including an express text-and-data-mining opt-out under **Article 4(3) of EU Directive 2019/790**. Commercial licensing: `contact@wirku.ng`.
