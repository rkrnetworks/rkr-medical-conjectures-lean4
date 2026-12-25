/-
 RKR Medical — Kernel-Verified Catalog-Wide Exact 2x2 Fisher Exact Test Suite (v3.2)
 Zero floating-point arithmetic, zero normal/chi-square approximations, zero SciPy/R.
 Closed-loop equivalence binom = choose proven in RKR_Medical_v3_2_Foundations.lean.
 Lean 4's kernel directly evaluates every exact hypergeometric upper tail and proves
 exact rational one-sided Fisher Exact bounds p < 10^-k.
 Zero Mathlib | Zero Sorry | Zero native_decide
 Author: RKR Networks LLP
-/

namespace RKR.Medical.V3_2.ExactFisherCatalog

set_option maxRecDepth 65536
set_option exponentiation.threshold 512

def binomAux : Nat → Nat → Nat → Nat → Nat
  | _, _, 0, acc => acc
  | n, i, r + 1, acc => binomAux n (i + 1) r (acc * (n - i) / (i + 1))

def binom (n k : Nat) : Nat :=
  if k > n then 0
  else
    let m := if k < n - k then k else n - k
    binomAux n 0 m 1

def fisherTailAux : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | _, _, _, _, 0, acc => acc
  | r1, r2, c1, x, rem + 1, acc =>
      let term := binom r1 x * binom r2 (c1 - x)
      fisherTailAux r1 r2 c1 (x + 1) rem (acc + term)

def fisherTailNum (a b c d : Nat) : Nat :=
  let r1 := a + b
  let r2 := c + d
  let c1 := a + c
  let xMax := if r1 < c1 then r1 else c1
  if a > xMax then 0
  else fisherTailAux r1 r2 c1 a (xMax - a + 1) 0

abbrev exactFisherLtInv (a b c d denom : Nat) : Prop :=
  fisherTailNum a b c d * denom < binom (a + b + c + d) (a + c)


-- Conjecture 26 RNase L ribosome A-site (57/63 vs 29/123) -> Exact Fisher p < 10^-18
theorem C026_ribosome_asite_fisher_p_lt_1e18 :
    exactFisherLtInv 57 6 29 94 (10 ^ 18) := by
  decide

-- Conjecture 26 RNase L blinded analysis 1 (45/58 vs 9/25) -> Exact Fisher p < 10^-3
theorem C026_blinded1_fisher_p_lt_1e3 :
    exactFisherLtInv 45 13 9 16 (10 ^ 3) := by
  decide

-- Conjecture 55 gar CD2 somatic inversion (75/104 vs 4/81) -> Exact Fisher p < 10^-21
theorem C055_gar_inversion_fisher_p_lt_1e21 :
    exactFisherLtInv 75 29 4 77 (10 ^ 21) := by
  decide

-- Conjecture 52 sevengill shark CD3 excision (10/16 vs 0/21) -> Exact Fisher p < 10^-4
theorem C052_shark_cd3_fisher_p_lt_1e4 :
    exactFisherLtInv 10 6 0 21 (10 ^ 4) := by
  decide

-- Conjecture 229 spadefoot frog BRCA1 loss (84/84 vs 0/9) -> Exact Fisher p < 10^-11
theorem C229_frog_brca1_fisher_p_lt_1e11 :
    exactFisherLtInv 84 0 0 9 (10 ^ 11) := by
  decide

-- Conjecture 104 sea anemone SRCR rewriting (28/28 vs 0/1007) -> Exact Fisher p < 10^-54
theorem C104_anemone_srcr_fisher_p_lt_1e54 :
    exactFisherLtInv 28 0 0 1007 (10 ^ 54) := by
  decide

-- Conjecture 283 Fanzor strand bias (46/412 vs 14/470) -> Exact Fisher p < 10^-6
theorem C283_fanzor_strand_fisher_p_lt_1e6 :
    exactFisherLtInv 46 366 14 456 (10 ^ 6) := by
  decide

-- Conjecture 290 MC38 disjoint mutations (665/666 vs 1/666) -> Exact Fisher p < 10^-300
theorem C290_mc38_disjoint_fisher_p_lt_1e300 :
    exactFisherLtInv 665 1 1 665 (10 ^ 300) := by
  decide

-- Conjecture 7 (54/91 vs 0/140) -> Exact Fisher p < 10^-27
theorem C007_catalog_fisher_p_lt_1e27 :
    exactFisherLtInv 54 37 0 140 (10 ^ 27) := by
  decide

-- Conjecture 13 (29/48 vs 1/19) -> Exact Fisher p < 10^-4
theorem C013_catalog_fisher_p_lt_1e4 :
    exactFisherLtInv 29 19 1 18 (10 ^ 4) := by
  decide

-- Conjecture 19 (150/190 vs 0/760) -> Exact Fisher p < 10^-137
theorem C019_catalog_fisher_p_lt_1e137 :
    exactFisherLtInv 150 40 0 760 (10 ^ 137) := by
  decide

-- Conjecture 23 (37/61 vs 38/210) -> Exact Fisher p < 10^-9
theorem C023_catalog_fisher_p_lt_1e9 :
    exactFisherLtInv 37 24 38 172 (10 ^ 9) := by
  decide

-- Conjecture 28 (12/77 vs 0/233) -> Exact Fisher p < 10^-7
theorem C028_catalog_fisher_p_lt_1e7 :
    exactFisherLtInv 12 65 0 233 (10 ^ 7) := by
  decide

-- Conjecture 30 (136/142 vs 4/94) -> Exact Fisher p < 10^-51
theorem C030_catalog_fisher_p_lt_1e51 :
    exactFisherLtInv 136 6 4 90 (10 ^ 51) := by
  decide

-- Conjecture 33 (40/83 vs 4/48) -> Exact Fisher p < 10^-5
theorem C033_catalog_fisher_p_lt_1e5 :
    exactFisherLtInv 40 43 4 44 (10 ^ 5) := by
  decide

-- Conjecture 36 (107/114 vs 0/153) -> Exact Fisher p < 10^-66
theorem C036_catalog_fisher_p_lt_1e66 :
    exactFisherLtInv 107 7 0 153 (10 ^ 66) := by
  decide

-- Conjecture 44 (44/121 vs 5/124) -> Exact Fisher p < 10^-10
theorem C044_catalog_fisher_p_lt_1e10 :
    exactFisherLtInv 44 77 5 119 (10 ^ 10) := by
  decide

-- Conjecture 54 (118/225 vs 20/298) -> Exact Fisher p < 10^-32
theorem C054_catalog_fisher_p_lt_1e32 :
    exactFisherLtInv 118 107 20 278 (10 ^ 32) := by
  decide

-- Conjecture 56 (30/41 vs 0/59) -> Exact Fisher p < 10^-15
theorem C056_catalog_fisher_p_lt_1e15 :
    exactFisherLtInv 30 11 0 59 (10 ^ 15) := by
  decide

-- Conjecture 65 (77/95 vs 1/839) -> Exact Fisher p < 10^-93
theorem C065_catalog_fisher_p_lt_1e93 :
    exactFisherLtInv 77 18 1 838 (10 ^ 93) := by
  decide

-- Conjecture 66 (27/31 vs 1/92) -> Exact Fisher p < 10^-21
theorem C066_catalog_fisher_p_lt_1e21 :
    exactFisherLtInv 27 4 1 91 (10 ^ 21) := by
  decide

-- Conjecture 68 (32/107 vs 0/486) -> Exact Fisher p < 10^-25
theorem C068_catalog_fisher_p_lt_1e25 :
    exactFisherLtInv 32 75 0 486 (10 ^ 25) := by
  decide

-- Conjecture 69 (19/40 vs 3/605) -> Exact Fisher p < 10^-21
theorem C069_catalog_fisher_p_lt_1e21 :
    exactFisherLtInv 19 21 3 602 (10 ^ 21) := by
  decide

-- Conjecture 73 (63/72 vs 4/327) -> Exact Fisher p < 10^-57
theorem C073_catalog_fisher_p_lt_1e57 :
    exactFisherLtInv 63 9 4 323 (10 ^ 57) := by
  decide

-- Conjecture 78 (31/57 vs 6/64) -> Exact Fisher p < 10^-7
theorem C078_catalog_fisher_p_lt_1e7 :
    exactFisherLtInv 31 26 6 58 (10 ^ 7) := by
  decide

-- Conjecture 90 (45/49 vs 2/84) -> Exact Fisher p < 10^-27
theorem C090_catalog_fisher_p_lt_1e27 :
    exactFisherLtInv 45 4 2 82 (10 ^ 27) := by
  decide

-- Conjecture 95 (42/47 vs 25/372) -> Exact Fisher p < 10^-33
theorem C095_catalog_fisher_p_lt_1e33 :
    exactFisherLtInv 42 5 25 347 (10 ^ 33) := by
  decide

-- Conjecture 97 (240/272 vs 1/23) -> Exact Fisher p < 10^-16
theorem C097_catalog_fisher_p_lt_1e16 :
    exactFisherLtInv 240 32 1 22 (10 ^ 16) := by
  decide

-- Conjecture 105 (179/351 vs 5/463) -> Exact Fisher p < 10^-71
theorem C105_catalog_fisher_p_lt_1e71 :
    exactFisherLtInv 179 172 5 458 (10 ^ 71) := by
  decide

-- Conjecture 113 (48/344 vs 0/255) -> Exact Fisher p < 10^-12
theorem C113_catalog_fisher_p_lt_1e12 :
    exactFisherLtInv 48 296 0 255 (10 ^ 12) := by
  decide

-- Conjecture 117 (32/34 vs 0/240) -> Exact Fisher p < 10^-39
theorem C117_catalog_fisher_p_lt_1e39 :
    exactFisherLtInv 32 2 0 240 (10 ^ 39) := by
  decide

-- Conjecture 122 (93/98 vs 0/113) -> Exact Fisher p < 10^-53
theorem C122_catalog_fisher_p_lt_1e53 :
    exactFisherLtInv 93 5 0 113 (10 ^ 53) := by
  decide

-- Conjecture 123 (190/306 vs 2/271) -> Exact Fisher p < 10^-66
theorem C123_catalog_fisher_p_lt_1e66 :
    exactFisherLtInv 190 116 2 269 (10 ^ 66) := by
  decide

-- Conjecture 126 (63/76 vs 2/51) -> Exact Fisher p < 10^-19
theorem C126_catalog_fisher_p_lt_1e19 :
    exactFisherLtInv 63 13 2 49 (10 ^ 19) := by
  decide

-- Conjecture 129 (96/99 vs 0/19) -> Exact Fisher p < 10^-18
theorem C129_catalog_fisher_p_lt_1e18 :
    exactFisherLtInv 96 3 0 19 (10 ^ 18) := by
  decide

-- Conjecture 132 (31/37 vs 0/54) -> Exact Fisher p < 10^-17
theorem C132_catalog_fisher_p_lt_1e17 :
    exactFisherLtInv 31 6 0 54 (10 ^ 17) := by
  decide

-- Conjecture 135 (14/17 vs 2/262) -> Exact Fisher p < 10^-18
theorem C135_catalog_fisher_p_lt_1e18 :
    exactFisherLtInv 14 3 2 260 (10 ^ 18) := by
  decide

-- Conjecture 137 (21/21 vs 3/125) -> Exact Fisher p < 10^-21
theorem C137_catalog_fisher_p_lt_1e21 :
    exactFisherLtInv 21 0 3 122 (10 ^ 21) := by
  decide

-- Conjecture 139 (31/35 vs 7/72) -> Exact Fisher p < 10^-15
theorem C139_catalog_fisher_p_lt_1e15 :
    exactFisherLtInv 31 4 7 65 (10 ^ 15) := by
  decide

-- Conjecture 151 (147/149 vs 13/948) -> Exact Fisher p < 10^-163
theorem C151_catalog_fisher_p_lt_1e163 :
    exactFisherLtInv 147 2 13 935 (10 ^ 163) := by
  decide

-- Conjecture 177 (15/43 vs 1/41) -> Exact Fisher p < 10^-3
theorem C177_catalog_fisher_p_lt_1e3 :
    exactFisherLtInv 15 28 1 40 (10 ^ 3) := by
  decide

-- Conjecture 191 (68/84 vs 1/17) -> Exact Fisher p < 10^-8
theorem C191_catalog_fisher_p_lt_1e8 :
    exactFisherLtInv 68 16 1 16 (10 ^ 8) := by
  decide

-- Conjecture 192 (130/314 vs 1/408) -> Exact Fisher p < 10^-53
theorem C192_catalog_fisher_p_lt_1e53 :
    exactFisherLtInv 130 184 1 407 (10 ^ 53) := by
  decide

-- Conjecture 193 (48/82 vs 10/187) -> Exact Fisher p < 10^-20
theorem C193_catalog_fisher_p_lt_1e20 :
    exactFisherLtInv 48 34 10 177 (10 ^ 20) := by
  decide

-- Conjecture 207 (27/56 vs 7/59) -> Exact Fisher p < 10^-4
theorem C207_catalog_fisher_p_lt_1e4 :
    exactFisherLtInv 27 29 7 52 (10 ^ 4) := by
  decide

-- Conjecture 217 (394/441 vs 23/441) -> Exact Fisher p < 10^-161
theorem C217_catalog_fisher_p_lt_1e161 :
    exactFisherLtInv 394 47 23 418 (10 ^ 161) := by
  decide

-- Conjecture 218 (20/48 vs 2/161) -> Exact Fisher p < 10^-12
theorem C218_catalog_fisher_p_lt_1e12 :
    exactFisherLtInv 20 28 2 159 (10 ^ 12) := by
  decide

-- Conjecture 222 (53/58 vs 8/35) -> Exact Fisher p < 10^-10
theorem C222_catalog_fisher_p_lt_1e10 :
    exactFisherLtInv 53 5 8 27 (10 ^ 10) := by
  decide

-- Conjecture 223 (47/64 vs 111/288) -> Exact Fisher p < 10^-6
theorem C223_catalog_fisher_p_lt_1e6 :
    exactFisherLtInv 47 17 111 177 (10 ^ 6) := by
  decide

-- Conjecture 228 (177/181 vs 25/138) -> Exact Fisher p < 10^-54
theorem C228_catalog_fisher_p_lt_1e54 :
    exactFisherLtInv 177 4 25 113 (10 ^ 54) := by
  decide

-- Conjecture 230 (21/37 vs 0/34) -> Exact Fisher p < 10^-7
theorem C230_catalog_fisher_p_lt_1e7 :
    exactFisherLtInv 21 16 0 34 (10 ^ 7) := by
  decide

-- Conjecture 232 (88/134 vs 9/896) -> Exact Fisher p < 10^-80
theorem C232_catalog_fisher_p_lt_1e80 :
    exactFisherLtInv 88 46 9 887 (10 ^ 80) := by
  decide

-- Conjecture 239 (43/56 vs 0/43) -> Exact Fisher p < 10^-16
theorem C239_catalog_fisher_p_lt_1e16 :
    exactFisherLtInv 43 13 0 43 (10 ^ 16) := by
  decide

-- Conjecture 245 (69/87 vs 21/139) -> Exact Fisher p < 10^-21
theorem C245_catalog_fisher_p_lt_1e21 :
    exactFisherLtInv 69 18 21 118 (10 ^ 21) := by
  decide

-- Conjecture 258 (45/59 vs 2/54) -> Exact Fisher p < 10^-15
theorem C258_catalog_fisher_p_lt_1e15 :
    exactFisherLtInv 45 14 2 52 (10 ^ 15) := by
  decide

-- Conjecture 264 (265/285 vs 6/17) -> Exact Fisher p < 10^-7
theorem C264_catalog_fisher_p_lt_1e7 :
    exactFisherLtInv 265 20 6 11 (10 ^ 7) := by
  decide

-- Conjecture 269 (428/500 vs 0/255) -> Exact Fisher p < 10^-134
theorem C269_catalog_fisher_p_lt_1e134 :
    exactFisherLtInv 428 72 0 255 (10 ^ 134) := by
  decide

-- Conjecture 272 (90/93 vs 0/78) -> Exact Fisher p < 10^-45
theorem C272_catalog_fisher_p_lt_1e45 :
    exactFisherLtInv 90 3 0 78 (10 ^ 45) := by
  decide

-- Conjecture 275 (38/46 vs 4/33) -> Exact Fisher p < 10^-9
theorem C275_catalog_fisher_p_lt_1e9 :
    exactFisherLtInv 38 8 4 29 (10 ^ 9) := by
  decide

-- Conjecture 287 (15/16 vs 0/11) -> Exact Fisher p < 10^-6
theorem C287_catalog_fisher_p_lt_1e6 :
    exactFisherLtInv 15 1 0 11 (10 ^ 6) := by
  decide

-- Conjecture 294 (503/522 vs 223/394) -> Exact Fisher p < 10^-51
theorem C294_catalog_fisher_p_lt_1e51 :
    exactFisherLtInv 503 19 223 171 (10 ^ 51) := by
  decide

-- Conjecture 295 (71/91 vs 3/104) -> Exact Fisher p < 10^-29
theorem C295_catalog_fisher_p_lt_1e29 :
    exactFisherLtInv 71 20 3 101 (10 ^ 29) := by
  decide

-- Conjecture 306 (188/195 vs 7/19) -> Exact Fisher p < 10^-9
theorem C306_catalog_fisher_p_lt_1e9 :
    exactFisherLtInv 188 7 7 12 (10 ^ 9) := by
  decide

-- Conjecture 312 (83/100 vs 2/181) -> Exact Fisher p < 10^-50
theorem C312_catalog_fisher_p_lt_1e50 :
    exactFisherLtInv 83 17 2 179 (10 ^ 50) := by
  decide

-- Conjecture 313 (52/122 vs 5/77) -> Exact Fisher p < 10^-8
theorem C313_catalog_fisher_p_lt_1e8 :
    exactFisherLtInv 52 70 5 72 (10 ^ 8) := by
  decide

-- Conjecture 314 (92/115 vs 0/146) -> Exact Fisher p < 10^-48
theorem C314_catalog_fisher_p_lt_1e48 :
    exactFisherLtInv 92 23 0 146 (10 ^ 48) := by
  decide

-- Conjecture 317 (71/97 vs 11/68) -> Exact Fisher p < 10^-12
theorem C317_catalog_fisher_p_lt_1e12 :
    exactFisherLtInv 71 26 11 57 (10 ^ 12) := by
  decide

-- Conjecture 319 (84/90 vs 2/15) -> Exact Fisher p < 10^-9
theorem C319_catalog_fisher_p_lt_1e9 :
    exactFisherLtInv 84 6 2 13 (10 ^ 9) := by
  decide

-- Conjecture 323 (14/16 vs 8/451) -> Exact Fisher p < 10^-18
theorem C323_catalog_fisher_p_lt_1e18 :
    exactFisherLtInv 14 2 8 443 (10 ^ 18) := by
  decide

end RKR.Medical.V3_2.ExactFisherCatalog
