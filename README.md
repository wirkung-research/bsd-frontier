---
license: other
license_name: polyform-noncommercial-1.0.0-no-claude
license_link: LICENSE
---

# `bsd-frontier` — The Birch and Swinnerton-Dyer Millennium Frontier (Parts I, II & III, `v3.0.0`)

[![License: PolyForm-NC-1.0.0 + No Claude](https://img.shields.io/badge/License-PolyForm--NC--1.0.0--NoClaude-red.svg)](LICENSE)

**Publisher / Rights Holder:** Wirkung Inc. (`https://wirku.ng`)  
**Author:** David Tom Foss (Wirkung Inc., `contact@wirku.ng`)  
**Version:** `3.0.0` (22 December 2026)  
**DOI:** [`10.5281/zenodo.25542535`](https://doi.org/10.5281/zenodo.25542535) (Concept DOI: [`10.5281/zenodo.25541475`](https://doi.org/10.5281/zenodo.25541475) | v2.0.0: [`10.5281/zenodo.25541967`](https://doi.org/10.5281/zenodo.25541967) | v1.0.0: [`10.5281/zenodo.25541476`](https://doi.org/10.5281/zenodo.25541476))  
**Completed Baseline Archives:** [`wirkung-research/grh`](https://github.com/wirkung-research/grh) v2.0.0 ([`10.5281/zenodo.25539634`](https://doi.org/10.5281/zenodo.25539634)) | [`wirkung-research/grand-rh`](https://github.com/wirkung-research/grand-rh) v1.0.0 ([`10.5281/zenodo.25540843`](https://doi.org/10.5281/zenodo.25540843))  
**Paper Copyright:** Copyright © 2026 Wirkung Inc. All rights reserved.  
**Verification Archive License:** `PolyForm-Noncommercial-1.0.0` + **No Claude / Anthropic Exclusion** (`LicenseRef-PolyForm-NC-1.0.0-NoClaude`, see [`LICENSE`](LICENSE); all rights reserved against Anthropic, PBC and its Affiliates, including EU DSM Directive 2019/790 Art. 4(3) TDM opt-out)  
**Papers (compiled PDFs):** [`Part III (v3.0.0)`](paper/Wirkung_BSD_Frontier_Part3_2026.pdf) | [`Part II (v2.0.0)`](paper/Wirkung_BSD_Frontier_Part2_2026.pdf) | [`Part I (v1.0.0)`](paper/Wirkung_BSD_Frontier_2026.pdf)  
**LaTeX & Markdown Mirrors:** [`Part III TeX`](paper/Wirkung_BSD_Frontier_Part3_2026.tex) / [`Part III MD`](paper/WIRKUNG_BSD_FRONTIER_PART3_2026.md) | [`Part II TeX`](paper/Wirkung_BSD_Frontier_Part2_2026.tex) / [`Part II MD`](paper/WIRKUNG_BSD_FRONTIER_PART2_2026.md) | [`Part I TeX`](paper/Wirkung_BSD_Frontier_2026.tex) / [`Part I MD`](paper/WIRKUNG_BSD_FRONTIER_2026.md)  
**Authoritative Inventory:** [`CATALOG.json`](CATALOG.json) | [`MANIFEST.sha256`](MANIFEST.sha256)

---

## 1. Cumulative Results (`178/178` Lean Theorems, `146/146` SMT-LIB 2.6)

The full leading Birch and Swinnerton-Dyer relation over $\mathbb{Q}$ is:

```math
\frac{L^{(r)}(E, 1)}{r!} = \frac{\Omega_E \cdot \mathrm{Reg}(E/\mathbb{Q}) \cdot |\mathrm{Sha}(E/\mathbb{Q})| \cdot \prod_{p \mid N} c_p}{|E(\mathbb{Q})_{\mathrm{tors}}|^2}.
```

Across **`178/178` zero-choice Pure `Lean 4.36.0` `Init`-core theorems** (`12` modules: `60` Part I + `58` Part II + `60` Part III) and **`15` standalone `SMT-LIB 2.6` suites** (`146/146` `UNSAT` + `146/146` non-vacuity `SAT`: `48` Part I + `48` Part II + `50` Part III), covering `14` benchmark curves and `30` explicit independent Mordell–Weil generators across ranks `0..6`:

### Part III (`v3.0.0` — Base Change, Rank `6`, `Q540` Hyperbolicity & Universal Law, `60` Lean + `50` SMT2)
1. **Shapiro–Iwasawa Base-Change Rank Jumps & Isotypic Pigeonhole Duality (`BsdV3BaseChangeEulerCore.lean`, `18` thms):** Restores $d_+ = d_- = [F:\mathbb{Q}] \ge 2$ and $\bigwedge^r_\Lambda H^1_{\mathrm{Iw}}(F_\infty, T_p E) \neq 0$ whenever $[F:\mathbb{Q}] \ge r$; closes all `2^k - 1` non-trivial twists unconditionally via GZK across six explicit biquadratic towers jumping `234446a1` ($4 \to 6$), `19047851a1` ($5 \to 8$), and rank-`6` `E_6` ($6 \to 8$) over totally real $\mathbb{Q}(\sqrt{5}, \sqrt{13})$; proves exact defect conservation and the Isotypic Exterior Pigeonhole obstruction ($m_0 \le 1$), $S_3/D_4$ Brauer parity, Skinner/Wei Zhang $r \le 1$ scope and Perrin-Riou/Rubin separating models, and the universal missing-vanishing law $\mathrm{gap}(r) = \lfloor(r-2)/2\rfloor$.
2. **Dokchitser–Nekovář Parity, Greenberg–Stevens & Exact `2`-Selmer Closures Through Rank `6` (`BsdV3ParityMazurTateCore.lean`, `16` thms):** Unconditional `2`-Selmer descent closes $\mathrm{rank}\,E(\mathbb{Q}) = 4, 5, 6$ and $\mathrm{Sha}(E/\mathbb{Q})[2^\infty] = 0$ on `234446a1`, `19047851a1`, and `E_6`, paired with Nekovář $d_1/d_2$ Bockstein exactness, Greenberg–Stevens $O(p^5)$ certification (`11a1, 15a1, 17a1, 26b1, 37b1`), and non-zero split-multiplicative $\mathcal{L}$-invariants (`p = 117223` on `234446a1`, `p = 2777` on `E_6`).
3. **Outward `Q540` Taylor/Jensen Hyperbolicity & Rank-`6` `E_6` Certification (`BsdV3Q512TaylorRank6Core.lean`, `16` thms; `BsdV3MasterSynthesisCore.lean`, `10` thms):** Certifies $|c_k| < 2^{-540}$ ($0 \le k < r$) and degree-$2/3$ shifted Jensen positivity ($D_2, D_3 > 0$) on `234446a1` and `19047851a1`; on Elkies's minimal-conductor rank-`6` curve `E_6: y² + xy = x³ + x² - 2582x + 48720` (`N = 5,187,563,742`, $\Delta = 6N > 0$), certifies all `6/6` outward `Q240` height-Gram minors ($\mathrm{Reg}_6 \approx 68.271377$, $|\mathrm{Sha}(E_6)| = 1$), Schneider $\mathrm{Reg}_p(E_6) \neq 0$ across `p ∈ {5, 7, 11, 13, 17, 19}` (anomalous $p = 5$: $v_5(\mathrm{Reg}_5) = 4 = r - 2$), and full unconditional GRH on $\mathbb{Q}(E_6[2], \sqrt{d})$ for all $d \neq 0$.

### Parts I & II (`v1.0.0` + `v2.0.0`, `118` Lean + `96` SMT2)
- Unconditional complex $\mathrm{ord}_{s=1} L(E,s) = \mathrm{rank}\,E(\mathbb{Q}) = r$ across `11/12` curves (all `6` rank-`2/3` benchmarks), Cassels–Tate $|\mathrm{Sha}| = m^2$, Mazur `15`, Ogg–Saito Kodaira–Tamagawa, division-free Tunnell–Rubin (`|Sha| = 4..49`), Kato–Mazur $p$-adic BSD & direct $5$-adic $|\mathrm{Sha}(1058d1)[5^\infty]| = 25$, Schneider $\mathrm{Reg}_p \neq 0$ and `Q240` regulators through rank `5` (`19047851a1`), unconditional $L(1) = L'(1) = L''(1) = 0$ at rank `5`, full unconditional GRH on $\mathbb{Q}(E[2], \sqrt{d})$ ($\Delta_E > 0$), and zero-ineffectivity $\mathrm{Sym}^2(E)$ modular-degree bounds.

---

## 2. Clean-Room Verification Archive

| Path | Contents |
|---|---|
| [`paper/`](paper/) | Compiled AMS monographs (Parts I, II, III PDFs), LaTeX sources, and Markdown mirrors. |
| [`proofs/`](proofs/) | `12` Zero-Choice Pure `Lean 4.36.0` `Init`-core modules (`178/178` theorems; `0` Mathlib, `0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`) verified by `lean`, `leanchecker-paranoid`, `con-leche`, and `con-ron`. |
| [`smt2/`](smt2/) | `15` standalone `SMT-LIB 2.6` proof suites (`146/146` `UNSAT` + `146/146` non-vacuity `SAT`) replayed by `Z3 4.15.4` and `Bitwuzla 0.11.0`. |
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
@misc{foss2026bsdfrontierv3,
  author       = {Foss, David Tom},
  title        = {The {Birch} and {Swinnerton-Dyer} Millennium Frontier, Part~{III} (v3.0.0): Base-Change {Iwasawa} Rank Jumps, {Dokchitser--Nekov\'a\v{r}} Parity, Outward {Q540} {Taylor/Jensen} Hyperbolicity, Rank-6 Certification, and the Universal $\lfloor(r-2)/2\rfloor$ Higher-Derivative Law},
  howpublished = {Wirkung Inc.},
  year         = {2026},
  month        = dec,
  doi          = {10.5281/zenodo.25542535},
  url          = {https://doi.org/10.5281/zenodo.25542535}
}
```

---

## 5. License & No Claude / Anthropic Exclusion

Licensed under **`PolyForm-Noncommercial-1.0.0`** with the **No Claude / Anthropic Exclusion** addendum (`LicenseRef-PolyForm-NC-1.0.0-NoClaude`, adapted from [`MITNC-1.0`](https://github.com/the-shop/mitnc)) — see [`LICENSE`](LICENSE). All rights are expressly reserved against **Anthropic, PBC**, its Affiliates, personnel acting on its behalf, and Anthropic-operated crawlers, pipelines, products, and models (including `Claude`, `Claude Code`, `ClaudeBot`, `Claude-Web`, `Claude-User`, `Claude-SearchBot`, and `anthropic-ai`), including an express text-and-data-mining opt-out under **Article 4(3) of EU Directive 2019/790**. Commercial licensing: `contact@wirku.ng`.
