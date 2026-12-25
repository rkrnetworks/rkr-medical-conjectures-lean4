# RKR Medical — Lean 4 Verification Suite (262 Non-Patented Claude Conjectures, v1.0)

**Author:** RKR Networks LLP  
**Scope:** Machine-checked catalog accounting, zero-patent-overlap certification (8 patented entries excluded), and published observed-vs-control integer margin checks across all 262 non-patented entries of Claude Conjectures Catalog I.  
**Dependencies:** Lean 4 only (zero Mathlib, zero external libraries, zero `sorry`, zero `native_decide`).

## Verify Locally

```bash
for f in *.lean; do
  echo "Checking $f ..."
  lean "$f"
done
```

Expected output: exit code `0` with zero errors and zero warnings across all 8 files.

## License & Notice

MIT License (see `LICENSE`). Independent Lean 4 verification by RKR Networks LLP; not affiliated with or endorsed by Anthropic.
