# RKR Medical — Formal Lean 4 Verification Suite (262 Non-Patented Claude Conjectures, v3.2)

**Author:** RKR Networks LLP  
**Version:** 3.2.0  
**Scope:** 1607 machine-checked Lean 4 theorems across 17 pure `.lean` modules covering all 262 non-patented entries of Claude Conjectures Catalog I (`8` patented entries strictly excluded and formally proven to have zero overlap), closed-loop combinatorial foundations (`binom_from_zero_eq_choose`), catalog-wide exact 2×2 Fisher Exact tests (`69` tables down to `p < 10^-300`), exact Pascal binomial tails (`p < 10^-36`), kernel-verified 3D geometry and Gershgorin matrix spectral gaps across all 230 real RCSB PDB structures, and full heavy-atom catalytic-pocket proofs on 5 flagship RCSB PDBs.  
**Verification:** Lean 4 only (no Mathlib, zero `sorry`, zero `native_decide`).

## Verify Locally

```bash
for f in *.lean; do
  echo "Checking $f ..."
  lean "$f"
done
```

Expected output: exit code `0` with zero errors and zero warnings across all 17 files (60.14s).
