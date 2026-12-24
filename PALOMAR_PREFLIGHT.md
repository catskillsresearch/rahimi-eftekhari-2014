# Palomar registration: Preana

The 145 theorems of the Lean 4 formalization of Zahra Eftekhari and Shahram Rahimi,
"Preana: Game Theory Based Prediction with Reinforcement Learning", *Natural Science* 6(13)
(2014), 1108-1121, are the [comparison targets](comparator.json):

| Declaration | Claim (AI-generated translation of the Lean statement) |
| --- | --- |
| `Preana.Profile.weight_nonneg` | For every profile $p$ and every player $i$, $0 \le w_i$. |
| `Preana.Profile.totalWeight_nonneg` | For every profile $p$, $0 \le W$. |
| `Preana.unnormPairwiseVote_antisymm` | For every profile and all real $y, z$, $\tilde{v}(y, z) = -\tilde{v}(z, y)$. |
| `Preana.pairwiseVote_antisymm` | For every profile, every span parameter, and all players $j, m$, $v^{jm} = -v^{mj}$. |
| `Preana.pairwiseVote_self` | For every profile, every span parameter, and every player $j$, $v^{jj} = 0$. |
| `Preana.unnormPairwiseVote_eq_sub_weightedL1` | For every profile and all real $y, z$, $\tilde{v}(y, z) = L_1(z) - L_1(y)$, where $L_1$ is the weighted $L^1$ distance. |
| `Preana.totalSupport_eq` | For every profile, span parameter, and player $j$, $\operatorname{TotalSupport}(j) = \bigl(\sum_m L_1(x_m) - n \, L_1(x_j)\bigr) / \operatorname{span}$. |
| `Preana.totalSupport_le_iff_weightedL1_ge` | If $0 < n$ and $0 < \operatorname{span}$, then for all players $j_1, j_2$, $\operatorname{TotalSupport}(j_1) \le \operatorname{TotalSupport}(j_2)$ if and only if $L_1(x_{j_2}) \le L_1(x_{j_1})$. |
| `Preana.weightedMedian_isCondorcetWinner` | If $\mu \in \mathbb{R}$ is a weighted median of the profile, then $\mu$ is a Condorcet winner: $0 \le \tilde{v}(\mu, y)$ for every real $y$. |
| `Preana.weightedMedian_minimizes_L1` | If $\mu \in \mathbb{R}$ is a weighted median of the profile, then $L_1(\mu) \le L_1(y)$ for every real $y$. |
| `Preana.weightedMedian_maximizes_totalSupport` | If $0 < n$, $0 < \operatorname{span}$, and the position $x_j$ of player $j$ is a weighted median, then $\operatorname{TotalSupport}(m) \le \operatorname{TotalSupport}(j)$ for every player $m$. |
| `Preana.exists_weightedMedian_player` | If $0 < n$, then there exists a player $j$ whose position $x_j$ is a weighted median of the profile. |
| `Preana.netSupport_antisymm` | For all players $i, j, k$, $a_k(i, j) = -a_k(j, i)$. |
| `Preana.probSuccessPrinted_gt_one_counterexample` | There exist a two-player profile $p$ and players $i, j$ with $1 < P_{\mathrm{printed}}(i, j)$; the witness is $c = (2, 1)$, $s = (1, 1)$, $x = (0, 1)$, $i = 0$, $j = 1$. |
| `Preana.probSuccessPrinted_neg_counterexample` | There exist a two-player profile $p$ and players $i, j$ with $P_{\mathrm{printed}}(i, j) < 0$; the witness is $c = (1, 2)$, $s = (1, 1)$, $x = (0, 1)$, $i = 0$, $j = 1$. |
| `Preana.probSuccessPrinted_zero_denom_counterexample` | There exist a two-player profile $p$ and players $i, j$ such that $0 < \sum_k \|a_k(i, j)\|$ and $\sum_k a_k(i, j) = 0$; the witness is $c = (1, 1)$, $s = (1, 1)$, $x = (0, 1)$, $i = 0$, $j = 1$. |
| `Preana.probSuccess_mem_Icc` | For every profile and all players $i, j$, $0 \le P_{\mathrm{rep}}(i, j)$ and $P_{\mathrm{rep}}(i, j) \le 1$. |
| `Preana.probSuccess_add_symm` | For every profile and all players $i, j$, if $0 < \sum_k \|a_k(i, j)\|$, then $P_{\mathrm{rep}}(i, j) + P_{\mathrm{rep}}(j, i) = 1$. |
| `Preana.probStatusQuoPrinted_gt_one_counterexample` | There exist $S, P : \operatorname{Fin} 3 \to \mathbb{R}$ such that $0 \le S_k \le 1$ and $0 \le P_k \le 1$ for every $k$, and $1 < Q_{\mathrm{printed}}(0, 1)$; the witness is $S = (1, 1, 1/2)$, $P = (1/2, 1/2, 4/5)$. |
| `Preana.probStatusQuo_mem_Icc` | If $0 \le S_k \le 1$ and $0 \le P_k \le 1$ for every $k$ with $k \ne i$ and $k \ne j$, then $0 \le Q_{\mathrm{rep}}(i, j)$ and $Q_{\mathrm{rep}}(i, j) \le 1$. |
| `Preana.probPositiveChange_zero_or_one` | For all real $x_i, x_j, \mu$, $T(x_i, x_j, \mu) = 0$ or $T(x_i, x_j, \mu) = 1$. |
| `Preana.probPositiveChange_iff_closer` | If $x_j \ne \mu$, $x_j \ne x_i$, $0 < \varepsilon$, $\varepsilon < \|\mu - x_j\|$, and $\varepsilon < \|x_i - x_j\|$, and if $x_j' = x_j + \varepsilon$ when $x_j < \mu$ and $x_j' = x_j - \varepsilon$ otherwise, then $\|x_i - x_j'\| < \|x_i - x_j\|$ if and only if $T(x_i, x_j, \mu) = 1$. |
| `Preana.betterBasePrinted_neg_counterexample` | $b_{\mathrm{printed}}(0, 4, 4, 4) = -\tfrac12$ and $b_{\mathrm{printed}}(0, 4, 4, 4) < 0$. |
| `Preana.betterBase_mem_Icc` | If $0 < x_{\max} - x_{\min}$ and $x_i, x_j, \mu \in [x_{\min}, x_{\max}]$, then $0 \le b_{bi}(x_i, x_j, \mu, x_{\max} - x_{\min})$ and $b_{bi}(x_i, x_j, \mu, x_{\max} - x_{\min}) \le \tfrac12$. |
| `Preana.worseBase_mem_Icc` | If $0 < x_{\max} - x_{\min}$ and $x_i, x_j, \mu \in [x_{\min}, x_{\max}]$, then $\tfrac12 \le b_{wi}(x_i, x_j, \mu, x_{\max} - x_{\min})$ and $b_{wi}(x_i, x_j, \mu, x_{\max} - x_{\min}) \le 1$. |
| `Preana.utilBase_anti_b` | If $0 \le b_1$, $b_1 \le b_2$, and $0 < r$, then $u(b_2, r) \le u(b_1, r)$. |
| `Preana.utilBase_bounds` | If $0 \le b$, $b \le 1$, and $0 < r$, then $-2 \le u(b, r)$ and $u(b, r) \le 2$. |
| `Preana.util_ordering` | If $0 \le d$, $d \le 1$, and $0 < r$, then $-2 \le U_{fi}(d, r)$, $U_{fi}(d, r) \le U_{sq}(r)$, $U_{sq}(r) \le U_{si}(d, r)$, and $U_{si}(d, r) \le 2$. |
| `Preana.util_better_worse_ordering` | If $0 < x_{\max} - x_{\min}$, $x_i, x_j, \mu \in [x_{\min}, x_{\max}]$, and $0 < r$, then, writing $\Delta = x_{\max} - x_{\min}$, $-2 \le U_{wi}$, $U_{wi} \le U_{sq}(r)$, $U_{sq}(r) \le U_{bi}$, and $U_{bi} \le 2$, where $U_{bi}$ and $U_{wi}$ are the repaired utilities at $(x_i, x_j, \mu, \Delta, r)$. |
| `Preana.utilBase_mono_r` | If $0 \le b$, $b \le 1$, $0 < r_1$, and $r_1 \le r_2$, then $u(b, r_1) \le u(b, r_2)$. |
| `Preana.utilStatusQuo_one` | $U_{sq}(1) = 0$. |
| `Preana.utilSuccess_one` | For every real $d$, $U_{si}(d, 1) = 2d$. |
| `Preana.utilFail_one` | For every real $d$, $U_{fi}(d, 1) = -(2d)$. |
| `Preana.utilSuccess_add_utilFail_one` | For every real $d$, $U_{si}(d, 1) + U_{fi}(d, 1) = 0$. |
| `Preana.expectedUtility_self_statusQuo` | For all real $S_j, P, T, r, U_{bi}, U_{wi}$, the expected utility with $Q = 1$, $U_{si} = U_{si}(0, r)$, $U_{fi} = U_{fi}(0, r)$, and $U_{sq} = U_{sq}(r)$ equals $0$. |
| `Preana.expectedUtility_mono_P` | If $0 \le S_j$, $U_{fi} \le U_{si}$, and $P_1 \le P_2$, then $E$ evaluated at $P_1$ is at most $E$ evaluated at $P_2$, all other arguments being equal. |
| `Preana.classifyScenario_swap` | For all real $e_i, e_j$, the classification of $(e_j, e_i)$ equals the swap of the classification of $(e_i, e_j)$. |
| `Preana.riskScore_mem_Icc` | If $S_{\min} \le S_{\mathrm{act}}$, $S_{\mathrm{act}} \le S_{\max}$, and $S_{\min} < S_{\max}$, then $-1 \le R$ and $R \le 1$. |
| `Preana.riskFactor_mem_Icc` | If $-1 \le R$ and $R \le 1$, then $\tfrac12 \le r(R)$ and $r(R) \le 2$. |
| `Preana.riskFactor_neg_one` | $r(-1) = 2$. |
| `Preana.riskFactor_zero` | $r(0) = 1$. |
| `Preana.riskFactor_one` | $r(1) = \tfrac12$. |
| `Preana.riskFactor_strictAntiOn` | If $-1 \le R_1$, $R_2 \le 1$, and $R_1 < R_2$, then $r(R_2) < r(R_1)$. |
| `Preana.riskFactor_neg` | If $-1 \le R$ and $R \le 1$, then $r(-R) = r(R)^{-1}$. |
| `Preana.updateRisk_gt_of_pos` | If $0 < \beta$, $0 < S_i$, and $0 < L$, then $r < r'$. |
| `Preana.updateRisk_lt_of_neg` | If $0 < \beta$, $0 < S_i$, and $L < 0$, then $r' < r$. |
| `Preana.updateRisk_salience_zero` | For all real $r, \beta$ and all $L \in \mathbb{Z}$, the update with $S_i = 0$ returns $r$. |
| `Preana.updateRisk_default_escapes_below_half` | The update of $r = \tfrac12$ with $\beta = \tfrac{1}{100}$, $S_i = 1$, and $L = -1$ equals $\tfrac{49}{100}$, and this value is $< \tfrac12$. |
| `Preana.updateRisk_escapes_below_zero` | For every real $r$ and all $\beta > 0$, $S_i > 0$, there exists $L \in \mathbb{Z}$ with $L < 0$ and $r' < 0$. |
| `Preana.updateRisk_escapes_above_two` | For every real $r$ and all $\beta > 0$, $S_i > 0$, there exists $L \in \mathbb{Z}$ with $0 < L$ and $2 < r'$. |
| `Preana.cs1_totalWeight` | The total weight of the Table 1 list is $4181/400$. |
| `Preana.cs1_median_is_business` | In the Table 1 list, $55/4$ is a weighted median. |
| `Preana.cs1_table2_median_is_business` | In the Table 2 list, $55/4$ is a weighted median. |
| `Preana.cs1_military_discrepancy` | Entry 5 of the Table 1 list has position $141/10$, entry 5 of the Table 2 list has position $14$, and these two positions are unequal. |
| `Preana.cs2_totalWeight` | The total weight of the Table 3 list is $677/1000$. |
| `Preana.cs2_median_is_seven` | $7$ is a weighted median of the Table 3 list. |
| `Preana.cs2_probSuccess_UK_vs_Germany` | On the Table 3 list, the repaired probability of success for position $10$ over position $4$ (UK's position over Germany's position) is $42/73$. |
| `Preana.cs3_totalWeight` | The total weight of the Table 4 list is $2911/2000$. |
| `Preana.cs3_median_is_five` | $5$ is a weighted median of the Table 4 list. |

## Files

- [Challenge.lean](Challenge.lean) is one self-contained file whose only import is `Mathlib`, as in pedersen-2014. It states the 145 theorems with `sorry`, under the same fully qualified names and kinds (`theorem`) as the library, and fixes the definitions, structures, inductives and the instance used in the statements, each a verbatim copy (docstrings included) of the declaration in `Preana/`, in the same order. The definitions are concrete, **not** fillable `definition_names`. Only the 59 theorem proofs are `sorry` in the Challenge.
- **Standalone compile.** Palomar compiles `Challenge.lean` on its own, with a search path that contains only the toolchain and the `.lake/packages` dependencies, not the repository's own `.lake/build`. So `Challenge.lean` must not import `Challenge.*`, `Preana.*` or any other repository module, and there must be no `Challenge/` directory. Check it from a scratch copy:

  ```sh
  TC=$(cd "$(dirname "$(lake env which lean)")/.." && pwd)   # run from the repository root first
  LP="$TC/lib/lean"; for d in .lake/packages/*/.lake/build/lib/lean; do LP="$LP:$PWD/$d"; done
  mkdir -p /tmp/standalone && cp Challenge.lean /tmp/standalone/
  (cd /tmp/standalone && LEAN_PATH="$LP" "$TC/bin/lean" -o Challenge.olean Challenge.lean)
  ```

  It must succeed, with only the 145 expected `sorry` warnings.
- **Numeral literals in definitions.** A real (or rational) numeral `n ≥ 2` written as a literal carries a generated `._proof_N` constant (`Nat.AtLeastTwo`), named after the declaration that first creates it in its module. With the library split into modules, a single-file Challenge named these differently, and the definition-value comparison failed. The library definitions therefore write such numerals as `((n : ℕ) : ℝ)` (or `((2 : ℕ) : ℚ)`), which generates no auxiliary constant: `IsWeightedMedian`, `utilBase`, `utilSuccess`, `utilFail`, `utilStatusQuo`, `betterBasePrinted`, `betterBase`, `worseBase`, `riskScore`, `riskFactor`, `isWeightedMedianQ`. The values are definitionally the same; nine proof scripts add `push_cast` after `unfold` so that `linarith` and `rw` see the numerals.
- [Solution.lean](Solution.lean) imports [Preana.lean](Preana.lean), which supplies the real proofs under the same fully qualified names.
- [comparator.json](comparator.json): `theorem_names` = the 145 names above; `definition_names` = `[]`; `permitted_axioms` = `propext`, `Classical.choice`, `Quot.sound`.
- [formalization.yaml](formalization.yaml): metadata, subject codes (arXiv cs.GT; MSC2020 91A35, 91A80, 91B12) and the observations below.
- `vendor/palomar-policy/` is a local snapshot of the Palomar policy, ignored by git as in pedersen-2014 and aec; it is created by the preflight policy sync.

## Observations

1. T5: printed Eq. 4 success probability P refuted by three two-player counterexamples.
2. T6: repaired P (absolute-value denominator) lies in [0, 1] for every profile. When the denominator is zero (distinct players with the same position, or all weights zero), the mathematical quotient is undefined; Lean's totalized division returns 0 in both directions, so P(i, j) + P(j, i) = 0. Complementarity P(i, j) + P(j, i) = 1 requires the positive-denominator hypothesis `0 < ∑ k, |netSupport p i j k|` of `probSuccess_add_symm`.
3. T7: printed status-quo probability Q exceeds 1 in a three-player counterexample.
4. T8: repaired Q lies in [0, 1].
5. T10: printed improvement-utility base is negative at (0, 4, 4, 4).
6. T11: repaired U_bi and U_wi bases bounded; utilities in [-2, 2] in the expected order.
7. T15: Eq. 7 risk update unbounded; single-update statements: for any beta > 0, S_i > 0 and initial r, some signed integer learning entry pushes one update below 0 or above 2; at beta = 0.01, S_i = 1, one update of r = 1/2 with L = -1 gives 0.49. No theorem covers repeated outcomes.
8. E1: Table 1 lists MILITARY at 14.10, Table 2 at 14.00; median 13.75 either way.
9. Multi-round case-study simulations not formalized; paper omits thresholds and movement rules.
10. T3: Preana's weighted aggregate-distance analogue of Black's median voter theorem; the pairwise comparison uses the sum of weighted distance differences, not weighted majority counts.
11. D2/T1: normalized antisymmetry, self-vote and total-support identities hold for any span by Lean's totalized division; a zero span makes every normalized vote and total support 0. The ordering and maximization results `totalSupport_le_iff_weightedL1_ge` and `weightedMedian_maximizes_totalSupport` require `0 < span`.
12. D9: `expectedUtility` takes component utilities as scalar inputs; substituting the perceived exponent r_ji is a way of using the generic formula, left to the caller.
13. Extensions beyond the paper: items X1-X7 add robust guarded variants for boundary cases and stronger results; these guards and stronger results go beyond the paper. Challenge.lean omits doc comments and blank lines to stay under the 1000-line limit.
14. None of the paper's authors was contacted.

See also [formalization.md](formalization.md) and [source_paraphrase.md](source_paraphrase.md).

## Local checks (2026-12-23, updated after the standalone-Challenge fix)

- Standalone compile of `Challenge.lean` in a scratch directory, with `LEAN_PATH` limited to the toolchain and `.lake/packages`: succeeds, with only the 145 expected `sorry` warnings.
- `lake build` and `lake build Challenge Solution`: succeed. Challenge reports only the 145 expected "declaration uses `sorry`" warnings.
- `palomar_preflight.sh --mechanical-only`: comparator configuration, Challenge import discipline, Challenge size, Lake manifest, no submodules, build, module-name clash, and Challenge/Solution type and definition-value comparison pass. The Comparator phase fails on this machine because bubblewrap cannot create its sandbox (`bwrap: Can't create file /run/user: Read-only file system`).
- `lake comparator --inadvisably-no-sandbox`: "Lean default kernel accepts the solution. Your solution is okay!"
- `palomar_axioms_check.sh`: all theorem targets use only `propext`, `Classical.choice`, `Quot.sound`.
- Sorry scan of `Preana/` and `Solution.lean`: none.
- `palomar_editorial_checks.py`: passed (145 compared declarations).
- `formalization.yaml` validates against the formalization.yaml v0.4 schema.

## Running the preflight

From the repository root, with the toolkit checked out as the sibling `../palomar-preflight`:

```sh
../palomar-preflight/palomar_preflight.sh \
  --project-root "$PWD" \
  --sorry-paths "Preana Solution.lean" \
  --mechanical-only
```

The Challenge's 145 `sorry` stubs are intended and are not in the `--sorry-paths`.

## Copyright and third-party material

No copy of the paper and no verbatim quotation or excerpt from Eftekhari and Rahimi (2014) is included in this repository; the paper is cited as Natural Science 6(13) (2014), 1108-1121, DOI 10.4236/ns.2014.613099. The writeup's green boxes quote the AI paraphrase in `source_paraphrase.md`. All original Lean code, scripts, writeup sources, and `Preana.pdf` in this repository are original work licensed under Apache-2.0 (see [LICENSE](LICENSE)), copyright 2026 Lars Warren Ericson (Catskills Research Company).

None of the paper's authors was contacted.
