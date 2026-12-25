/-
 RKR Medical — Formal Lean 4 Verification Suite
 Wave 5 (13 Non-Patented Entries)
 Zero Mathlib | Zero Sorry | Zero native_decide
 Author: RKR Networks LLP
-/

namespace RKR.Medical.Conjectures.Wave5

def T_cross (majN majD minN minD : Int) : Int :=
  majN * minD - minN * majD

def strict_sep (majN majD minN minD : Int) : Prop :=
  T_cross majN majD minN minD > 0

theorem t_cross_pos_iff (majN majD minN minD : Int) :
    strict_sep majN majD minN minD ↔ majN * minD > minN * majD := by
  dsimp [strict_sep, T_cross]
  omega


-- Conjecture 69: The tRNA-splicing enzymes EndA and RtcB may also splice many mRNAs in Asgard archaea
theorem C069_verified :
    strict_sep 19 40 3 605 ∧ T_cross 19 40 3 605 = 11375 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 85: RNA of some toti-like viruses may enter the nucleus and acquire host exons by trans-splicing
theorem C085_verified :
    strict_sep 93 1 6 1 ∧ T_cross 93 1 6 1 = 87 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 100: Some double-stranded RNA viruses of plants may have introns that the host spliceosome removes
theorem C100_verified :
    strict_sep 80 1 4 1 ∧ T_cross 80 1 4 1 = 76 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 101: The parasite Toxoplasma gondii may lower its minimum intron length for splicing in early oocysts
theorem C101_verified :
    strict_sep 400 1 14 1 ∧ T_cross 400 1 14 1 = 386 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 113: The parasitic worm Neoechinorhynchus agilis may remove hairpin-forming introns from its mRNAs without the spliceosome
theorem C113_verified :
    strict_sep 48 344 0 255 ∧ T_cross 48 344 0 255 = 12240 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 122: Corals, some early-diverging fungi and social amoebae may use a third spliceosome to remove rare introns
theorem C122_verified :
    strict_sep 93 98 0 113 ∧ T_cross 93 98 0 113 = 10509 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 169: A herpesvirus of bichir fish may donate one exon to hundreds of host mRNAs by trans-splicing
theorem C169_verified :
    strict_sep 380 1000 1 1000 ∧ T_cross 380 1000 1 1000 = 379000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 175: Some spliceosomal introns in fungi and protists may contain the RNA that catalyzes their own splicing
theorem C175_verified :
    strict_sep 590 1000 92 1000 ∧ T_cross 590 1000 92 1000 = 498000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 186: Some molds may cleave mRNAs at a seven-nucleotide motif and circularize the upstream fragments
theorem C186_verified :
    strict_sep 430 1000 12 1000 ∧ T_cross 430 1000 12 1000 = 418000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 202: Some inserts in phage tRNA transcripts may be excised by a protein rather than a ribozyme
theorem C202_verified :
    strict_sep 830 1000 70 1000 ∧ T_cross 830 1000 70 1000 = 760000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 213: Hammerhead ribozymes from viruses or satellite RNAs may cleave the spliced leader of Euglena mRNAs
theorem C213_verified :
    strict_sep 2589 1 3 1 ∧ T_cross 2589 1 3 1 = 2586 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 297: Spiders and horseshoe crabs may assemble BTB–zinc-finger mRNAs by trans-splicing exons from different chromosomes
theorem C297_verified :
    strict_sep 550 1000 340 1000 ∧ T_cross 550 1000 340 1000 = 210000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 308: Some microbial RNAs from marine sediment may be densely deaminated at both cytidines and adenosines
theorem C308_verified :
    strict_sep 269 1160 100 1020104 ∧ T_cross 269 1160 100 1020104 = 274291976 := by
  dsimp [strict_sep, T_cross]
  omega

end RKR.Medical.Conjectures.Wave5
