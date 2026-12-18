# Official `lean-verify` (`audit.py`) Report — `JSP-000819`

This report records the results of running the official `TheJustinSunPrize/awards`
`skills/lean-verify/scripts/audit.py` (`preflight` + `run`) against immutable **Proof Commit A**
(`674366cb1a750843b5b81510d6fee4a683797bf4`) of `https://github.com/haoruilee/jsp-000819-lean`.

## Summary

- **Problem ID**: `JSP-000819` (Erdős Problem #986 — Bradač 2026, Theorem 1, `arXiv:2605.28793`)
- **Proof Commit A**: `674366cb1a750843b5b81510d6fee4a683797bf4`
- **Toolchain**: `leanprover/lean4:v4.36.0` (Lake `5.0.0-src+611c117`, Lean `4.36.0`)
- **`preflight` status**: `ready_for_target_checks: true`, `issues: []`
- **`run` exit code**: `0`
- **`mechanical_status`**: `standard_axioms_only`
- **`inputs_stable`**: `true`
- **Manifest SHA-256**: `7c2f7417d6d92b690ab0bc0ee3f27b5d46c14a37b430dd3959ec2887b43a07e2`
- **Script SHA-256**: `5db45dddcb4d588bc27e7c7161fbca5cedaa3e73e1c40843d21f5a214323cd07`

## Target Results (4 / 4 `standard_axioms_only`)

| Target ID | Role | Declaration | Status | Axioms |
| --- | --- | --- | --- | --- |
| `bradac_2026_theorem` | `theorem` | `JSP000819.bradac_2026_theorem` | `standard_axioms_only` | `[propext, Classical.choice, Quot.sound]` |
| `erdos_986` | `theorem` | `JSP000819.erdos_986` | `standard_axioms_only` | `[propext, Classical.choice, Quot.sound]` |
| `erdos_986_semantic_bridge` | `bridge` | `JSP000819.Verification.erdos_986_semantic_bridge` | `standard_axioms_only` | `[propext, Classical.choice, Quot.sound]` |
| `bradac_2026_semantic_bridge` | `bridge` | `JSP000819.Verification.bradac_2026_semantic_bridge` | `standard_axioms_only` | `[propext, Classical.choice, Quot.sound]` |

## Recorded Source File SHA-256 Digests at Commit A

| File | SHA-256 |
| --- | --- |
| `JSP000819/Main.lean` | `b7132f5aef76d701d0c27deafff73cec4e593b45ebe6c312c07540ac80ff7fdf` |
| `verification/SemanticBridge.lean` | `6dab88936d69872b9a9b1c5d4acce32e890934f50e71142f2f44dc9045c1950b` |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lakefile.toml` | `08c6bf4b862f1d948c1038cf99887ff3d17991d477b8d7deb97417508524ad4c` |
| `lake-manifest.json` | `78f2a8e620e69af07dce8c6930cddef1ed313c1851df44adee6123b981720d4a` |
