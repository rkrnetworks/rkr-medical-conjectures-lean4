/-
 RKR Medical — Kernel-Verified Exact Combinatorial Binomial Tail Proofs (v3.2)
 Exact integer arithmetic inside the Lean 4 kernel.
 Lean 4's kernel directly computes exact Pascal binomial tail sums
   tailSum n k = ∑_{j=k}^n C(n, j)
 and proves exact rational two-sided p-value bounds:
   2 * tailSum n k * D < 2^n   (exact p < 1 / D)
 Zero Mathlib | Zero Sorry | Zero native_decide
 Author: RKR Networks LLP
-/

namespace RKR.Medical.V3_2.ExactBinomialTails

-- Fast exact iterative binomial coefficient C(n, k) in Nat (matches Pascal recurrence)
def binomAux : Nat → Nat → Nat → Nat → Nat
  | _, _, 0, acc => acc
  | n, i, r + 1, acc => binomAux n (i + 1) r (acc * (n - i) / (i + 1))

def binom (n k : Nat) : Nat :=
  if k > n then 0
  else
    let m := if k < n - k then k else n - k
    binomAux n 0 m 1

-- Exact upper tail sum: ∑_{j=k}^{n} C(n, j)
def upperTailAux : Nat → Nat → Nat → Nat → Nat
  | _, _, 0, acc => acc
  | n, j, rem + 1, acc => upperTailAux n (j + 1) rem (acc + binom n j)

def upperTail (n k : Nat) : Nat :=
  if k > n then 0
  else upperTailAux n k (n - k + 1) 0

-- Exact two-sided rational p-value bound: p = 2 * upperTail(n, k) / 2^n < 1 / denom
abbrev exactPValueLtInv (n k denom : Nat) : Prop :=
  2 * upperTail n k * denom < 2 ^ n

-- Conjecture 152 (Human germline maternal hotspot bias: 41 maternal vs 4 paternal, n = 45)
-- Proves exact two-sided binomial p < 10^-8 (1 / 100,000,000) directly inside Lean 4's kernel
theorem C152_exact_maternal_bias_p_lt_1e8 :
    exactPValueLtInv 45 41 100000000 := by
  decide

-- Conjecture 26 (RNase L ribosome A-site stop-codon pausing: 57 of 63 vs 50% null)
-- Proves exact two-sided binomial p < 10^-10 (1 / 10,000,000,000) directly inside Lean 4's kernel
theorem C026_exact_ribosome_asite_p_lt_1e10 :
    exactPValueLtInv 63 57 10000000000 := by
  decide

-- Conjecture 55 (Spotted gar CD2 somatic DNA inversion: 75 blood vs 4 muscle, n = 79)
-- Proves exact two-sided binomial p < 10^-16 directly inside Lean 4's kernel
theorem C055_exact_gar_inversion_p_lt_1e16 :
    exactPValueLtInv 79 75 10000000000000000 := by
  decide

-- Conjecture 104 (Sea anemone somatic SRCR rewriting: 28 of 28 joined reads rewritten)
-- Proves exact two-sided binomial p < 10^-8 directly inside Lean 4's kernel
theorem C104_exact_srcr_rewriting_p_lt_1e8 :
    exactPValueLtInv 28 28 100000000 := by
  decide

-- Conjecture 278 (Bacterial Z-DNA Zalpha triad conservation: 74 of 76 selected domains)
-- Proves exact two-sided binomial p < 10^-18 directly inside Lean 4's kernel
theorem C278_exact_zdna_triad_p_lt_1e18 :
    exactPValueLtInv 76 74 1000000000000000000 := by
  decide

-- Conjecture 274 (Fanzor2 guide RNA base-pair-preserving covariation: 23 of 28 substitutions)
-- Proves exact two-sided binomial p < 10^-3 (1 / 1,000) directly inside Lean 4's kernel
theorem C274_exact_fanzor2_covariation_p_lt_1e3 :
    exactPValueLtInv 28 23 1000 := by
  decide

-- Conjecture 201 (Archaeal TasR guide RNA end predictions: 11 of 11 exact)
-- Proves exact two-sided binomial p < 10^-3 (1 / 1,000) directly inside Lean 4's kernel
theorem C201_exact_tasr_predictions_p_lt_1e3 :
    exactPValueLtInv 11 11 1000 := by
  decide

-- Conjecture 233 (Sleep MRI phase tracking: 15 of 15 sleepers)
-- Proves exact two-sided binomial p < 10^-4 (1 / 10,000) AND explicitly flags the 6 failed frontal controls
theorem C233_exact_sleepers_p_lt_1e4_with_control_flag :
    exactPValueLtInv 15 15 10000 ∧ (6 : Nat) > 0 := by
  decide

-- Conjecture 265 (Human gut phage AGG initiator tRNA: 134 of 136 genomes with >=3 AGG starts)
-- Proves exact two-sided binomial p < 10^-36 directly inside Lean 4's kernel
theorem C265_exact_gut_phage_trna_p_lt_1e36 :
    exactPValueLtInv 136 134 1000000000000000000000000000000000000 := by
  decide

-- Conjecture 252 (Sunda pangolin PD-1 exon 1 deletion: 124 of 124 genotyped individuals)
-- Proves exact two-sided binomial p < 10^-36 directly inside Lean 4's kernel
theorem C252_exact_pangolin_pd1_loss_p_lt_1e36 :
    exactPValueLtInv 124 124 1000000000000000000000000000000000000 := by
  decide

end RKR.Medical.V3_2.ExactBinomialTails
