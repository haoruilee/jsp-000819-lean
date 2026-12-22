# Third-Party Notices and Attribution

This repository contains an original, clean-room Lean 4 formalization of **JSP-000819**
(Erdős Problem #986: polynomial-over-polylogarithmic lower bounds for off-diagonal clique Ramsey
numbers $R(s, k) \ge C k^{s-1} / (\log k)^{2s-4}$).

## Upstream Lean Libraries (Pinned via Lake)

1. **`leanprover-community/mathlib4`**
   - URL: https://github.com/leanprover-community/mathlib4
   - Revision: `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
   - License: Apache License 2.0 (Copyright The Mathlib Community)

## Statement Alignment Reference

- **`google-deepmind/formal-conjectures`** (`FormalConjectures/ErdosProblems/986.lean`)
  - URL: https://github.com/google-deepmind/formal-conjectures
  - License: Apache License 2.0 (Copyright The Formal Conjectures Authors)
  - Reference formulation for the complement-clique Ramsey definition bridged in
    `verification/SemanticBridge.lean`.

## Mathematical Sources Credited

- **Domagoj Bradač**, *Off-diagonal Ramsey numbers*, `arXiv:2605.28793` (2026), Theorem 1.
- **Paul Erdős**, original 1947 conjecture recorded as Problem #986 at
  https://www.erdosproblems.com/986 (`Chung` & `Graham`, *Erdős on Graphs*).
