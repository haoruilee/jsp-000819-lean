# JSP-000819 (Erdős Problem #986) — Clean-Room Lean 4 Formalization

Complete, self-contained Lean 4 (`v4.36.0`, pure Mathlib) formalization of Domagoj Bradač's 2026 breakthrough on off-diagonal clique Ramsey numbers (**Erdős Problem #986** / **JSP-000819**):

> **Theorem (`JSP000819.bradac_2026_theorem`, Bradač 2026, Theorem 1, `arXiv:2605.28793`):**
> For every integer $s \ge 3$, there exists a constant $C = C(s) > 0$ such that for all sufficiently large $k$,
> $$R(s, k) \ge C \frac{k^{s - 1}}{(\log k)^{2s - 4}}.$$

> **Corollary (`JSP000819.erdos_986`):**
> For every integer $s \ge 3$, there exist constants $c, C > 0$ such that eventually as $k \to \infty$,
> $$R(s, k) \ge C \frac{k^{s - 1}}{(\log k)^c}.$$

## Mathematical Architecture

This formalization is authored clean-room from Bradač (2026), *Off-diagonal Ramsey numbers* (`arXiv:2605.28793`), with zero measure theory and zero spectral-theorem dependencies:

| Module | Contents |
| --- | --- |
| `JSP000819/Defs.lean` | Classical Ramsey definitions (`IsGraphRamsey`, `classicalRamsey`), complement equivalence (`indepSetFree_iff_compl_cliqueFree`), Erdős–Szekeres finiteness (`isGraphRamsey_choose`), and witness lower bound (`lt_classicalRamsey_of_witness`). |
| `JSP000819/PolarityGraph.lean` | Projective polarity graph `PG t q` over prime `q` (`ZMod q`), exact vertex/degree/common-neighbor and subspace point counts (`card_PG_mem_submodule`, `card_PG_ortho_submodule`), and an eigenvalue-free Expander Mixing Lemma (`expander_mixing_polarity`) proved directly via Cauchy–Schwarz. |
| `JSP000819/Probabilistic.lean` | Pure `Finset` finite-averaging proofs of Bradač Lemmas 2.2 (`exists_cliqueFree_of_T_free`), 2.3 (`ramsey_lower_of_indep_count`), and 2.6 (`tuple_tree_counting`). |
| `JSP000819/Digraph.lean` | The product digraph `D*(t, q)`, linear-algebraic proof of `T_{t+1}`-freeness (`DStar_T_free`, Bradač Lemma 2.10), and container/marking forward-independent tuple bound (`fwi_DStar_bound`, Bradač Lemma 2.11). |
| `JSP000819/Main.lean` | Prime selection via Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`), assembling `bradac_2026_theorem` (explicit exponent `2s - 4`) and `erdos_986`. |
| `verification/SemanticBridge.lean` | Bridges `JSP000819.classicalRamsey` to the complement-clique formulation `sInf {n | ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree s ∧ Gᶜ.CliqueFree k)}` (`erdos_986_semantic_bridge`, `bradac_2026_semantic_bridge`). |

## Reproduction & Verification

Toolchain: `leanprover/lean4:v4.36.0` (pure Mathlib `v4.36.0`, no third-party proof libraries).

```bash
lake exe cache get
lake build JSP000819 verification.SemanticBridge

# Strict zero-trust, warning-as-error check on every source file
for f in JSP000819/Defs.lean JSP000819/PolarityGraph.lean JSP000819/Probabilistic.lean \
         JSP000819/Digraph.lean JSP000819/Main.lean JSP000819.lean \
         verification/SemanticBridge.lean; do
  lake env lean --trust=0 -DwarningAsError=true "$f"
done

# Independent kernel export check (one leaf module per invocation on Lean v4.36.0)
for m in JSP000819.Defs JSP000819.PolarityGraph JSP000819.Probabilistic \
         JSP000819.Digraph JSP000819.Main verification.SemanticBridge; do
  lake env leanchecker "$m"
done

# Linter check
lake exe runLinter --no-build
lake exe runLinter --no-build verification.SemanticBridge
```

All main theorems depend strictly on the three standard Lean axioms `[propext, Classical.choice, Quot.sound]` with zero `sorry` and zero `native_decide`.

## Authorship & Attribution

- **Lean 4 formalization**: `@haoruilee` (clean-room original formalization in pure Mathlib `v4.36.0`).
- **Mathematical proof**: Domagoj Bradač, *Off-diagonal Ramsey numbers*, `arXiv:2605.28793` (2026), resolving Erdős Problem #986 (`JSP-000819`).

## License

Apache License 2.0 (see [LICENSE](LICENSE)).
