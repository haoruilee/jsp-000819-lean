# Independent Multi-Kernel Verification Report (`JSP-000819`)

This report records independent external kernel verification of the exact Proof Commit A
(`674366cb1a750843b5b81510d6fee4a683797bf4`) exported from `JSP000819.Main` using Lean `v4.36.0`'s
`leanexport` and checked by two completely independent external Rust kernels:

1. **`con-ron --verified`** (formally verified external Lean 4 kernel checker)
2. **`nanoda_bin 0.4.17`** (independent Rust Lean 4 kernel checker with `unpermitted_axiom_hard_error: true` and `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`)

## Summary

- **Proof Commit A**: `674366cb1a750843b5b81510d6fee4a683797bf4`
- **Exported module**: `JSP000819.Main`
- **Exported target declarations**: `JSP000819.bradac_2026_theorem`, `JSP000819.erdos_986`
- **Export artifact**: `236.14 MiB` (`247,610,009` bytes), SHA-256 `89810e7d1ac41aa4f6de0d430fc60bc06ba82e51a34c26129cf4bad0038c1d24`, exported in `7.07s`
- **Kernel 1 (Lean `v4.36.0` + `leanchecker`)**: **PASS** (`--trust=0 -DwarningAsError=true` on all 7 files + per-leaf-module `leanchecker` exit `0` on all 6 leaf modules)
- **Kernel 2 (`con-ron --verified --jobs=8`)**: **PASS** (`exit 0`, `9.46s`, `con-ron: accepted 37130 declarations (--verified)`)
- **Kernel 3 (`nanoda_bin 0.4.17`)**: **PASS** (`exit 0`, `11.79s`, `Checked 38840 declarations with no typechecker errors`; `unpermitted_axiom_hard_error: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`)

## Raw Kernel Outputs

### `con-ron --verified --jobs=8`
```text
STDOUT:
con-ron: accepted 37130 declarations (--verified)

STDERR:
con-ron: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
```

### `nanoda_bin 0.4.17`
```text
Config:
{
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true
}

STDOUT:
Checked 38840 declarations with no typechecker errors, 1 pretty printer errors: [
    "Unable to print axioms",
]
```
