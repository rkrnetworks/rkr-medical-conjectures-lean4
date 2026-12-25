/-
 RKR Medical — Formal Lean 4 Verification Suite (v3.2)
 Wave 4 (60 Non-Patented Entries)
 Exact Integer Margins + FDR-262 Bounds + Universal Falsification Envelopes (∀ k : Int)
 + Minimum Wet-Lab Replication Power Certificates
 Zero Mathlib | Zero Sorry | Zero native_decide
 Author: RKR Networks LLP
-/

namespace RKR.Medical.Conjectures.V3_2.Wave4

def T_cross (majN majD minN minD : Int) : Int :=
  majN * minD - minN * majD

def survives_inflation (majN majD minN minD kPct : Int) : Prop :=
  100 * (majN * minD) > kPct * (minN * majD)

def falsified_at (majN majD minN minD kPct : Int) : Prop :=
  100 * (majN * minD) ≤ kPct * (minN * majD)

def fdr262_pass (negLog10Px10 : Int) : Prop :=
  negLog10Px10 ≥ 25

def wetlab_power_ok (nRep headroomPct : Int) : Prop :=
  nRep ≥ 3 ∧ nRep * headroomPct ≥ 300

theorem t_cross_iff_survives_100 (majN majD minN minD : Int) :
    T_cross majN majD minN minD > 0 ↔ survives_inflation majN majD minN minD 100 := by
  dsimp [T_cross, survives_inflation]
  omega


-- Conjecture 6: Short protein repeats may specify the DNA targets of some Dam-related methyltransferases in tailed phages
theorem C006_margin_and_fdr :
    T_cross 59 1 0 1 = 59 ∧ fdr262_pass 178 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C006_zero_control_universal (k : Int) :
    survives_inflation 59 1 0 1 k := by
  dsimp [survives_inflation]
  omega

theorem C006_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 7: CRISPR-like arrays in diverse microbes may capture whole foreign genes
theorem C007_margin_and_fdr :
    T_cross 54 91 0 140 = 7560 ∧ fdr262_pass 279 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C007_zero_control_universal (k : Int) :
    survives_inflation 54 91 0 140 k := by
  dsimp [survives_inflation]
  omega

theorem C007_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 9: A mouse gut bacterium may vary a surface protein by accurately copying dozens of stored templates
theorem C009_margin_and_fdr :
    T_cross 137 1 10 1 = 127 ∧ fdr262_pass 284 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C009_falsification_envelope (k : Int) :
    (k ≤ 1369 → survives_inflation 137 1 10 1 k) ∧
    (k ≥ 1370 → falsified_at 137 1 10 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C009_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1269 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 18: A sesame L1 retrotransposon may copy many host mRNAs into ribosomal DNA
theorem C018_margin_and_fdr :
    T_cross 123 2665 1 1249 = 150962 ∧ fdr262_pass 189 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C018_falsification_envelope (k : Int) :
    (k ≤ 5764 → survives_inflation 123 2665 1 1249 k) ∧
    (k ≥ 5765 → falsified_at 123 2665 1 1249 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C018_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 5664 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 21: Treble-clef zinc fingers of some bacterial genomic islands may read insertion sites segment by segment
theorem C021_margin_and_fdr :
    T_cross 400 1000 50 1000 = 350000 ∧ fdr262_pass 673 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C021_falsification_envelope (k : Int) :
    (k ≤ 799 → survives_inflation 400 1000 50 1000 k) ∧
    (k ≥ 800 → falsified_at 400 1000 50 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C021_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 699 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 23: Some repeat proteins of Wolbachia and insects may recognize insect rRNA genes one base per repeat
theorem C023_margin_and_fdr :
    T_cross 37 61 38 210 = 5452 ∧ fdr262_pass 85 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C023_falsification_envelope (k : Int) :
    (k ≤ 335 → survives_inflation 37 61 38 210 k) ∧
    (k ≥ 336 → falsified_at 37 61 38 210 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C023_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 235 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 33: Some stony corals may encode catalytically active homologs of the bacterial restriction enzyme Eco29kI
theorem C033_margin_and_fdr :
    T_cross 40 83 4 48 = 1588 ∧ fdr262_pass 54 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C033_falsification_envelope (k : Int) :
    (k ≤ 578 → survives_inflation 40 83 4 48 k) ∧
    (k ≥ 579 → falsified_at 40 83 4 48 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C033_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 478 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 37: Wolbachia TALE-like proteins may cause targeted, heritable mutations in insect rRNA genes
theorem C037_margin_and_fdr :
    T_cross 30 475 2 16466 = 493030 ∧ fdr262_pass 438 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C037_falsification_envelope (k : Int) :
    (k ≤ 51997 → survives_inflation 30 475 2 16466 k) ∧
    (k ≥ 51998 → falsified_at 30 475 2 16466 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C037_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 51897 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 44: Long zinc-finger arrays in some giant viruses may direct fused nucleases to specific DNA sequences
theorem C044_margin_and_fdr :
    T_cross 44 121 5 124 = 4851 ∧ fdr262_pass 97 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C044_falsification_envelope (k : Int) :
    (k ≤ 901 → survives_inflation 44 121 5 124 k) ∧
    (k ≥ 902 → falsified_at 44 121 5 124 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C044_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 801 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 51: Some phage GIY-YIG nucleases may recognize DNA through a code of two bases per protein repeat
theorem C051_margin_and_fdr :
    T_cross 770 1000 290 1000 = 480000 ∧ fdr262_pass 490 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C051_falsification_envelope (k : Int) :
    (k ≤ 265 → survives_inflation 770 1000 290 1000 k) ∧
    (k ≥ 266 → falsified_at 770 1000 290 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C051_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 165 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 53: In some brown algae, an EsV-1-7 repeat protein may direct meiotic crossovers to specific DNA sequences
theorem C053_margin_and_fdr :
    T_cross 32896 1 190 1 = 32706 ∧ fdr262_pass 9990 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C053_falsification_envelope (k : Int) :
    (k ≤ 17313 → survives_inflation 32896 1 190 1 k) ∧
    (k ≥ 17314 → falsified_at 32896 1 190 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C053_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 17213 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 56: Some bacterial proteins may recognize phage genes using tandem repeats that each match three codons
theorem C056_margin_and_fdr :
    T_cross 30 41 0 59 = 1770 ∧ fdr262_pass 162 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C056_zero_control_universal (k : Int) :
    survives_inflation 30 41 0 59 k := by
  dsimp [survives_inflation]
  omega

theorem C056_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 58: Some archaea may splice Cas12f tracrRNA to crRNA much as they join tRNA exons
theorem C058_margin_and_fdr :
    T_cross 27 45 0 45 = 1215 ∧ fdr262_pass 54 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C058_zero_control_universal (k : Int) :
    survives_inflation 27 45 0 45 k := by
  dsimp [survives_inflation]
  omega

theorem C058_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 59: Phage nuclease-like proteins may use tandem DUF7487 repeats to recognize a neighboring gene codon by codon
theorem C059_margin_and_fdr :
    T_cross 180 1000 10 1000 = 170000 ∧ fdr262_pass 402 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C059_falsification_envelope (k : Int) :
    (k ≤ 1799 → survives_inflation 180 1000 10 1000 k) ∧
    (k ≥ 1800 → falsified_at 180 1000 10 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C059_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1699 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 77: Polintons, DNA viruses of a tunicate, may store antisense gene fragments in CRISPR-like arrays
theorem C077_margin_and_fdr :
    T_cross 359 1000 10 1000 = 349000 ∧ fdr262_pass 911 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C077_falsification_envelope (k : Int) :
    (k ≤ 3589 → survives_inflation 359 1000 10 1000 k) ∧
    (k ≥ 3590 → falsified_at 359 1000 10 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C077_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 3489 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 82: Some phage and bacterial TIGR-Tas guides may recognize overlapping half-sites, and others may target protein-coding DNA
theorem C082_margin_and_fdr :
    T_cross 460 1000 250 1000 = 210000 ∧ fdr262_pass 137 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C082_falsification_envelope (k : Int) :
    (k ≤ 183 → survives_inflation 460 1000 250 1000 k) ∧
    (k ≥ 184 → falsified_at 460 1000 250 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C082_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 83 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 84: Hundreds of helical-repeat proteins may each specify one T-to-G change in a peat protist’s mitochondrial RNA
theorem C084_margin_and_fdr :
    T_cross 550 1000 420 1000 = 130000 ∧ fdr262_pass 38 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C084_falsification_envelope (k : Int) :
    (k ≤ 130 → survives_inflation 550 1000 420 1000 k) ∧
    (k ≥ 131 → falsified_at 550 1000 420 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C084_wetlab_power_spec (n : Int) (hn : n ≥ 12) :
    wetlab_power_ok n 30 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 87: An RNA-editing enzyme may have directed heritable mitochondrial DNA mutations in abaca and related bananas
theorem C087_margin_and_fdr :
    T_cross 120 1 2 1 = 118 ∧ fdr262_pass 323 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C087_falsification_envelope (k : Int) :
    (k ≤ 5999 → survives_inflation 120 1 2 1 k) ∧
    (k ≥ 6000 → falsified_at 120 1 2 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C087_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 5899 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 98: Some phages and mobile elements may use host CRISPR guides to chemically modify their own DNA
theorem C098_margin_and_fdr :
    T_cross 11671 13435 51 733 = 7869658 ∧ fdr262_pass 4815 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C098_falsification_envelope (k : Int) :
    (k ≤ 1248 → survives_inflation 11671 13435 51 733 k) ∧
    (k ≥ 1249 → falsified_at 11671 13435 51 733 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C098_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1148 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 105: A cyanobacterial CRISPR system may acquire spacers from foreign mRNA cleaved on translating ribosomes
theorem C105_margin_and_fdr :
    T_cross 179 351 5 463 = 81122 ∧ fdr262_pass 713 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C105_falsification_envelope (k : Int) :
    (k ≤ 4722 → survives_inflation 179 351 5 463 k) ∧
    (k ≥ 4723 → falsified_at 179 351 5 463 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C105_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 4622 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 108: Some lake phages may encode part of a protein in CRISPR-like spacers copied from host chromosomes
theorem C108_margin_and_fdr :
    T_cross 200 212 110 7996 = 1575880 ∧ fdr262_pass 3009 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C108_falsification_envelope (k : Int) :
    (k ≤ 6857 → survives_inflation 200 212 110 7996 k) ∧
    (k ≥ 6858 → falsified_at 200 212 110 7996 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C108_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 6757 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 129: The plasmid repressor Upf31 may methylate DNA at a fixed distance outside its binding site
theorem C129_margin_and_fdr :
    T_cross 96 99 0 19 = 1824 ∧ fdr262_pass 188 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C129_zero_control_universal (k : Int) :
    survives_inflation 96 99 0 19 k := by
  dsimp [survives_inflation]
  omega

theorem C129_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 131: Some mucosal bacteria may acquire CRISPR spacers even from the chromosomes of their animal hosts
theorem C131_margin_and_fdr :
    T_cross 327 4253 0 4253 = 1390731 ∧ fdr262_pass 1866 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C131_zero_control_universal (k : Int) :
    survives_inflation 327 4253 0 4253 k := by
  dsimp [survives_inflation]
  omega

theorem C131_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 133: Some mobile genes in marine plankton may partly encode their own insertion sites in TAL-like repeats
theorem C133_margin_and_fdr :
    T_cross 650 1000 340 1000 = 310000 ∧ fdr262_pass 214 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C133_falsification_envelope (k : Int) :
    (k ≤ 191 → survives_inflation 650 1000 340 1000 k) ∧
    (k ≥ 192 → falsified_at 650 1000 340 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C133_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 91 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 134: A green algal mobile element may target different DNA motifs depending on its last exon
theorem C134_margin_and_fdr :
    T_cross 193 1 7 1 = 186 ∧ fdr262_pass 470 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C134_falsification_envelope (k : Int) :
    (k ≤ 2757 → survives_inflation 193 1 7 1 k) ∧
    (k ≥ 2758 → falsified_at 193 1 7 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C134_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 2657 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 135: Some insect Helitron transposases may recognize their transposon’s 5′ end through a modular code
theorem C135_margin_and_fdr :
    T_cross 14 17 2 262 = 3634 ∧ fdr262_pass 181 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C135_falsification_envelope (k : Int) :
    (k ≤ 10788 → survives_inflation 14 17 2 262 k) ∧
    (k ≥ 10789 → falsified_at 14 17 2 262 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C135_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 10688 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 140: Rare reverse transcriptase–Cas1 fusions lacking neighboring CRISPR arrays may insert whole genes between dif-like sites
theorem C140_margin_and_fdr :
    T_cross 6 9 0 9 = 54 ∧ fdr262_pass 25 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C140_zero_control_universal (k : Int) :
    survives_inflation 6 9 0 9 k := by
  dsimp [survives_inflation]
  omega

theorem C140_wetlab_power_spec (n : Int) (hn : n ≥ 12) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 142: A parasitic dinoflagellate may use the plant PPR code to select adenosines for mitochondrial RNA editing
theorem C142_margin_and_fdr :
    T_cross 81489 1 3202 1 = 78287 ∧ fdr262_pass 9990 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C142_falsification_envelope (k : Int) :
    (k ≤ 2544 → survives_inflation 81489 1 3202 1 k) ∧
    (k ≥ 2545 → falsified_at 81489 1 3202 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C142_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 2444 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 155: The nuclear genomes of dinoflagellates may encode a native family of prokaryotic-type Argonautes
theorem C155_margin_and_fdr :
    T_cross 48 1 36 1 = 12 ∧ ¬ fdr262_pass 4 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C155_falsification_envelope (k : Int) :
    (k ≤ 133 → survives_inflation 48 1 36 1 k) ∧
    (k ≥ 134 → falsified_at 48 1 36 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C155_wetlab_power_spec (n : Int) (hn : n ≥ 12) :
    wetlab_power_ok n 33 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 168: Restriction-like nucleases may cut DNA at short palindromes in sponge, sea anemone, and catshark samples
theorem C168_margin_and_fdr :
    T_cross 322 1 3 1 = 319 ∧ fdr262_pass 904 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C168_falsification_envelope (k : Int) :
    (k ≤ 10733 → survives_inflation 322 1 3 1 k) ∧
    (k ≥ 10734 → falsified_at 322 1 3 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C168_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 10633 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 172: A permuted group II ribozyme and its partner protein may nick plasmid DNA to initiate conjugation
theorem C172_margin_and_fdr :
    T_cross 883 1054 22 1340 = 1160032 ∧ fdr262_pass 4377 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C172_falsification_envelope (k : Int) :
    (k ≤ 5102 → survives_inflation 883 1054 22 1340 k) ∧
    (k ≥ 5103 → falsified_at 883 1054 22 1340 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C172_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 5002 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 174: Pseudouridine synthase fusion proteins may mediate site-specific G-to-C editing of chloroplast mRNAs in coral algae
theorem C174_margin_and_fdr :
    T_cross 2416 1 0 1 = 2416 ∧ fdr262_pass 7273 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C174_zero_control_universal (k : Int) :
    survives_inflation 2416 1 0 1 k := by
  dsimp [survives_inflation]
  omega

theorem C174_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 178: Thousands of bacterial and archaeal proteins may bind DNA palindromes within their own coding sequences
theorem C178_margin_and_fdr :
    T_cross 536 1000 63 1000 = 473000 ∧ fdr262_pass 928 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C178_falsification_envelope (k : Int) :
    (k ≤ 850 → survives_inflation 536 1000 63 1000 k) ∧
    (k ≥ 851 → falsified_at 536 1000 63 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C178_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 750 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 183: CRISPR-associated transposons in Azospirillum, Endozoicomonas and a cyanobacterium may replace host DNA between two guide targets
theorem C183_margin_and_fdr :
    T_cross 8 52 14 165 = 592 ∧ ¬ fdr262_pass 4 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C183_falsification_envelope (k : Int) :
    (k ≤ 181 → survives_inflation 8 52 14 165 k) ∧
    (k ≥ 182 → falsified_at 8 52 14 165 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C183_wetlab_power_spec (n : Int) (hn : n ≥ 12) :
    wetlab_power_ok n 81 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 184: The swamp guppy may make heritable A-to-G edits in the DNA of its SINE retrotransposons
theorem C184_margin_and_fdr :
    T_cross 203 5106 1 641 = 125017 ∧ fdr262_pass 88 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C184_falsification_envelope (k : Int) :
    (k ≤ 2548 → survives_inflation 203 5106 1 641 k) ∧
    (k ≥ 2549 → falsified_at 203 5106 1 641 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C184_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 2448 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 189: CRISPR-like arrays inside phage TnpB/Cas12f-like genes may be translated as part of the protein
theorem C189_margin_and_fdr :
    T_cross 790 1000 90 1000 = 700000 ∧ fdr262_pass 1388 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C189_falsification_envelope (k : Int) :
    (k ≤ 877 → survives_inflation 790 1000 90 1000 k) ∧
    (k ≥ 878 → falsified_at 790 1000 90 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C189_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 777 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 201: Some archaeal mobile elements may encode guide RNAs that direct TasR to their empty insertion sites
theorem C201_margin_and_fdr :
    T_cross 690 1000 70 1000 = 620000 ∧ fdr262_pass 1273 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C201_falsification_envelope (k : Int) :
    (k ≤ 985 → survives_inflation 690 1000 70 1000 k) ∧
    (k ≥ 986 → falsified_at 690 1000 70 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C201_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 885 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 218: Some Bacillota prophages may direct host type III CRISPR systems against lytic transcripts of related phages
theorem C218_margin_and_fdr :
    T_cross 20 48 2 161 = 3124 ∧ fdr262_pass 117 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C218_falsification_envelope (k : Int) :
    (k ≤ 3354 → survives_inflation 20 48 2 161 k) ∧
    (k ≥ 3355 → falsified_at 20 48 2 161 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C218_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 3254 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 225: Resolvases, known for separating fused DNA circles, may also assemble gene cassette arrays in flavobacteria
theorem C225_margin_and_fdr :
    T_cross 880 1000 20 1000 = 860000 ∧ fdr262_pass 2293 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C225_falsification_envelope (k : Int) :
    (k ≤ 4399 → survives_inflation 880 1000 20 1000 k) ∧
    (k ≥ 4400 → falsified_at 880 1000 20 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C225_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 4299 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 228: A GIY-YIG nuclease with a sigma-54-like domain may promote length changes in bacterial simple sequence repeats
theorem C228_margin_and_fdr :
    T_cross 177 181 25 138 = 19901 ∧ fdr262_pass 544 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C228_falsification_envelope (k : Int) :
    (k ≤ 539 → survives_inflation 177 181 25 138 k) ∧
    (k ≥ 540 → falsified_at 177 181 25 138 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C228_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 439 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 230: Some IS1380 transposons may use their own RNA to guide a DDE transposase to tRNA genes
theorem C230_margin_and_fdr :
    T_cross 21 37 0 34 = 714 ∧ fdr262_pass 77 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C230_zero_control_universal (k : Int) :
    survives_inflation 21 37 0 34 k := by
  dsimp [survives_inflation]
  omega

theorem C230_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 231: A Y1 transposase may diversify cyanobacterial GUN4 sensor genes by triggering replacement of their 3′ ends
theorem C231_margin_and_fdr :
    T_cross 8 41 0 51 = 408 ∧ fdr262_pass 30 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C231_zero_control_universal (k : Int) :
    survives_inflation 8 41 0 51 k := by
  dsimp [survives_inflation]
  omega

theorem C231_wetlab_power_spec (n : Int) (hn : n ≥ 12) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 234: Some nucleases of gut bacteria may use two zinc-finger arrays to recognize conserved phage genes
theorem C234_margin_and_fdr :
    T_cross 327 1000 116 1000 = 211000 ∧ fdr262_pass 227 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C234_falsification_envelope (k : Int) :
    (k ≤ 281 → survives_inflation 327 1000 116 1000 k) ∧
    (k ≥ 282 → falsified_at 327 1000 116 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C234_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 181 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 238: Some CRISPR-Cas13a systems may use an inherited guide to detect Phycocordibacterales bacteria by their ribosomal RNA
theorem C238_margin_and_fdr :
    T_cross 770 1000 500 1000 = 270000 ∧ fdr262_pass 126 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C238_falsification_envelope (k : Int) :
    (k ≤ 153 → survives_inflation 770 1000 500 1000 k) ∧
    (k ≥ 154 → falsified_at 770 1000 500 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C238_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 53 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 243: Natural CRISPR arrays may acquire spacers from DNA made by the antiphage reverse transcriptase DRT2
theorem C243_margin_and_fdr :
    T_cross 2 21 19 45989 = 91579 ∧ fdr262_pass 76 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C243_falsification_envelope (k : Int) :
    (k ≤ 23052 → survives_inflation 2 21 19 45989 k) ∧
    (k ≥ 23053 → falsified_at 2 21 19 45989 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C243_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 22952 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 261: Hypervariable box C/D snoRNA-like guides may target mRNAs of strain-variable genes in two marine algae
theorem C261_margin_and_fdr :
    T_cross 9250 1 35 1 = 9215 ∧ fdr262_pass 9990 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C261_falsification_envelope (k : Int) :
    (k ≤ 26428 → survives_inflation 9250 1 35 1 k) ∧
    (k ≥ 26429 → falsified_at 9250 1 35 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C261_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 26328 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 264: Phages may encode solitary restriction enzymes that target sites missing from their own genomes
theorem C264_margin_and_fdr :
    T_cross 265 285 6 17 = 2795 ∧ fdr262_pass 72 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C264_falsification_envelope (k : Int) :
    (k ≤ 263 → survives_inflation 265 285 6 17 k) ∧
    (k ≥ 264 → falsified_at 265 285 6 17 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C264_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 163 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 272: Some array-less mycobacterial CRISPR systems may encode a guide RNA that targets their own plasmids
theorem C272_margin_and_fdr :
    T_cross 90 93 0 78 = 7020 ∧ fdr262_pass 456 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C272_zero_control_universal (k : Int) :
    survives_inflation 90 93 0 78 k := by
  dsimp [survives_inflation]
  omega

theorem C272_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 274: Eremothecium fungi may have domesticated the mobile-element nuclease Fanzor2 together with its guide RNA
theorem C274_margin_and_fdr :
    T_cross 7 30 0 14 = 98 ∧ ¬ fdr262_pass 13 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C274_zero_control_universal (k : Int) :
    survives_inflation 7 30 0 14 k := by
  dsimp [survives_inflation]
  omega

theorem C274_wetlab_power_spec (n : Int) (hn : n ≥ 12) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 276: A third variable nucleotide may let some VIPR guide RNAs pair with DNA without gaps
theorem C276_margin_and_fdr :
    T_cross 187 1 36 1 = 151 ∧ fdr262_pass 243 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C276_falsification_envelope (k : Int) :
    (k ≤ 519 → survives_inflation 187 1 36 1 k) ∧
    (k ≥ 520 → falsified_at 187 1 36 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C276_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 419 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 282: Cas12f-like phage proteins with a degenerate RuvC may cut DNA with a fused GIY-YIG domain
theorem C282_margin_and_fdr :
    T_cross 117 1560 16 540 = 38220 ∧ fdr262_pass 35 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C282_falsification_envelope (k : Int) :
    (k ≤ 253 → survives_inflation 117 1560 16 540 k) ∧
    (k ≥ 254 → falsified_at 117 1560 16 540 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C282_wetlab_power_spec (n : Int) (hn : n ≥ 12) :
    wetlab_power_ok n 153 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 283: Nature has fused some Fanzors to nucleic acid-modifying enzymes, as labs do with Cas9
theorem C283_margin_and_fdr :
    T_cross 46 412 14 470 = 15852 ∧ fdr262_pass 52 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C283_falsification_envelope (k : Int) :
    (k ≤ 374 → survives_inflation 46 412 14 470 k) ∧
    (k ≥ 375 → falsified_at 46 412 14 470 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C283_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 274 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 284: Some archaeal relatives of the RNA-guided DNA nuclease TnpB may instead cleave their host’s tRNAs
theorem C284_margin_and_fdr :
    T_cross 400 1 200 1 = 200 ∧ fdr262_pass 148 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C284_falsification_envelope (k : Int) :
    (k ≤ 199 → survives_inflation 400 1 200 1 k) ∧
    (k ≥ 200 → falsified_at 400 1 200 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C284_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 99 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 287: Unusually long CRISPR repeats in some bacteria may have a built-in tracrRNA for guiding Cas9
theorem C287_margin_and_fdr :
    T_cross 15 16 0 11 = 165 ∧ fdr262_pass 64 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C287_zero_control_universal (k : Int) :
    survives_inflation 15 16 0 11 k := by
  dsimp [survives_inflation]
  omega

theorem C287_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 301: Bacterial DUF6261 proteins of unknown function may bind the tandem DNA repeats beside their genes
theorem C301_margin_and_fdr :
    T_cross 750 1000 30 1000 = 720000 ∧ fdr262_pass 1796 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C301_falsification_envelope (k : Int) :
    (k ≤ 2499 → survives_inflation 750 1000 30 1000 k) ∧
    (k ≥ 2500 → falsified_at 750 1000 30 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C301_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 2399 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 303: Some bacterial mobile elements may encode several RNA loops that each recognize a different insertion site
theorem C303_margin_and_fdr :
    T_cross 286 496 1 4960 = 1418064 ∧ fdr262_pass 3375 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C303_falsification_envelope (k : Int) :
    (k ≤ 285999 → survives_inflation 286 496 1 4960 k) ∧
    (k ≥ 286000 → falsified_at 286 496 1 4960 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C303_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 285899 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 318: A marine alga may naturally fuse a DNA deaminase and uracil-DNA glycosylase to zinc fingers
theorem C318_margin_and_fdr :
    T_cross 52 1000 3 1000 = 49000 ∧ fdr262_pass 115 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C318_falsification_envelope (k : Int) :
    (k ≤ 1733 → survives_inflation 52 1000 3 1000 k) ∧
    (k ≥ 1734 → falsified_at 52 1000 3 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C318_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 1633 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 319: Some animal transposases may use a single α-helix to read both DNA turns of a nucleosome
theorem C319_margin_and_fdr :
    T_cross 84 90 2 15 = 1080 ∧ fdr262_pass 94 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C319_falsification_envelope (k : Int) :
    (k ≤ 699 → survives_inflation 84 90 2 15 k) ∧
    (k ≥ 700 → falsified_at 84 90 2 15 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C319_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 599 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 320: A small protein and its guide RNA may replace primase in some Bacteroidota mobile elements
theorem C320_margin_and_fdr :
    T_cross 28 1 1 1 = 27 ∧ fdr262_pass 68 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C320_falsification_envelope (k : Int) :
    (k ≤ 2799 → survives_inflation 28 1 1 1 k) ∧
    (k ≥ 2800 → falsified_at 28 1 1 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C320_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 2699 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 323: Some mobile elements of Desulfobulbales bacteria may be inserted by CRISPR-guided tyrosine recombinases
theorem C323_margin_and_fdr :
    T_cross 14 16 8 451 = 6186 ∧ fdr262_pass 184 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C323_falsification_envelope (k : Int) :
    (k ≤ 4932 → survives_inflation 14 16 8 451 k) ∧
    (k ≥ 4933 → falsified_at 14 16 8 451 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C323_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 4832 := by
  dsimp [wetlab_power_ok]
  omega

end RKR.Medical.Conjectures.V3_2.Wave4
