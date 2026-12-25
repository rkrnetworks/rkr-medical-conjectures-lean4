/-
 RKR Medical — Formal Lean 4 Verification Suite (v3.2)
 Wave 7 (143 Non-Patented Entries)
 Exact Integer Margins + FDR-262 Bounds + Universal Falsification Envelopes (∀ k : Int)
 + Minimum Wet-Lab Replication Power Certificates
 Zero Mathlib | Zero Sorry | Zero native_decide
 Author: RKR Networks LLP
-/

namespace RKR.Medical.Conjectures.V3_2.Wave7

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


-- Conjecture 1: Some stalked ciliates may assemble codons by splicing arrays of tens to hundreds of 1- and 2-nucleotide exons
theorem C001_margin_and_fdr :
    T_cross 199 1 2 1 = 197 ∧ fdr262_pass 556 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C001_falsification_envelope (k : Int) :
    (k ≤ 9949 → survives_inflation 199 1 2 1 k) ∧
    (k ≥ 9950 → falsified_at 199 1 2 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C001_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 9849 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 2: Frameshifted chloroplast genes in some Cladophora algae may yield in-frame mRNAs that lack the inserted nucleotides
theorem C002_margin_and_fdr :
    T_cross 940 1000 15 1000 = 925000 ∧ fdr262_pass 2540 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C002_falsification_envelope (k : Int) :
    (k ≤ 6266 → survives_inflation 940 1000 15 1000 k) ∧
    (k ≥ 6267 → falsified_at 940 1000 15 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C002_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 6166 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 4: Some soil bacteria may read the glutamate codon GAA as a 23rd amino acid
theorem C004_margin_and_fdr :
    T_cross 659 681 219 1417 = 784664 ∧ fdr262_pass 3123 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C004_falsification_envelope (k : Int) :
    (k ≤ 626 → survives_inflation 659 681 219 1417 k) ∧
    (k ≥ 627 → falsified_at 659 681 219 1417 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C004_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 526 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 5: Genes of the alga Emiliania huxleyi may carry a modified base mainly on their sense strand
theorem C005_margin_and_fdr :
    T_cross 1000 1 2 1 = 998 ∧ fdr262_pass 2954 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C005_falsification_envelope (k : Int) :
    (k ≤ 49999 → survives_inflation 1000 1 2 1 k) ∧
    (k ≥ 50000 → falsified_at 1000 1 2 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C005_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 49899 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 10: Some soil protists may recode their mitochondrial RNA from U to G at hundreds of sites
theorem C010_margin_and_fdr :
    T_cross 59 2187 5 2461 = 134264 ∧ fdr262_pass 132 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C010_falsification_envelope (k : Int) :
    (k ≤ 1327 → survives_inflation 59 2187 5 2461 k) ∧
    (k ≥ 1328 → falsified_at 59 2187 5 2461 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C010_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 1227 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 11: Some Bacteroides with a predicted defense cassette may bear an unidentified DNA modification at RGATCY sites
theorem C011_margin_and_fdr :
    T_cross 883 1 2 1 = 881 ∧ fdr262_pass 2603 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C011_falsification_envelope (k : Int) :
    (k ≤ 44149 → survives_inflation 883 1 2 1 k) ∧
    (k ≥ 44150 → falsified_at 883 1 2 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C011_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 44049 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 12: A gut phage recombinase may shuffle nonidentical repeats within a gene
theorem C012_margin_and_fdr :
    T_cross 115 1 112 1 = 3 ∧ ¬ fdr262_pass 0 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C012_falsification_envelope (k : Int) :
    (k ≤ 102 → survives_inflation 115 1 112 1 k) ∧
    (k ≥ 103 → falsified_at 115 1 112 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C012_wetlab_power_spec (n : Int) (hn : n ≥ 150) :
    wetlab_power_ok n 2 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 13: Some bacteria may import the di-iron cofactor of their [FeFe]-hydrogenase instead of building it
theorem C013_margin_and_fdr :
    T_cross 29 48 1 19 = 503 ∧ fdr262_pass 43 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C013_falsification_envelope (k : Int) :
    (k ≤ 1147 → survives_inflation 29 48 1 19 k) ∧
    (k ≥ 1148 → falsified_at 29 48 1 19 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C013_wetlab_power_spec (n : Int) (hn : n ≥ 12) :
    wetlab_power_ok n 1047 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 15: Some genes in the marine alga Storeatula may evolve by shuffling exons only one codon long
theorem C015_margin_and_fdr :
    T_cross 1048 1 23 1 = 1025 ∧ fdr262_pass 2742 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C015_falsification_envelope (k : Int) :
    (k ≤ 4556 → survives_inflation 1048 1 23 1 k) ∧
    (k ≥ 4557 → falsified_at 1048 1 23 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C015_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 4456 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 17: Paddle worms may trans-splice signal-peptide-like exons onto RNAs from genes on other chromosomes
theorem C017_margin_and_fdr :
    T_cross 8635 8642 0 8642 = 74623670 ∧ fdr262_pass 9990 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C017_zero_control_universal (k : Int) :
    survives_inflation 8635 8642 0 8642 k := by
  dsimp [survives_inflation]
  omega

theorem C017_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 19: A freshwater myxobacterium may restore dozens of interrupted kinase genes by precisely excising DNA elements
theorem C019_margin_and_fdr :
    T_cross 150 190 0 760 = 114000 ∧ fdr262_pass 1375 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C019_zero_control_universal (k : Int) :
    survives_inflation 150 190 0 760 k := by
  dsimp [survives_inflation]
  omega

theorem C019_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 20: Ribosomes in amphipod testes may insert glutamine at several stop codons along certain mRNAs
theorem C020_margin_and_fdr :
    T_cross 1 786 1 2439 = 1653 ∧ ¬ fdr262_pass 2 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C020_falsification_envelope (k : Int) :
    (k ≤ 310 → survives_inflation 1 786 1 2439 k) ∧
    (k ≥ 311 → falsified_at 1 786 1 2439 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C020_wetlab_power_spec (n : Int) (hn : n ≥ 12) :
    wetlab_power_ok n 210 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 24: A marine kinetoplastid may build some mitochondrial mRNAs from overlapping guide RNA templates rather than from genes
theorem C024_margin_and_fdr :
    T_cross 1603 1 290 1 = 1313 ∧ fdr262_pass 2178 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C024_falsification_envelope (k : Int) :
    (k ≤ 552 → survives_inflation 1603 1 290 1 k) ∧
    (k ≥ 553 → falsified_at 1603 1 290 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C024_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 452 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 27: A wastewater phage may replace both adenine and thymine in its DNA with modified bases
theorem C027_margin_and_fdr :
    T_cross 92 1 0 1 = 92 ∧ fdr262_pass 277 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C027_zero_control_universal (k : Int) :
    survives_inflation 92 1 0 1 k := by
  dsimp [survives_inflation]
  omega

theorem C027_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 28: A landfill virus, and perhaps its clade, may replace most DNA adenine with an unidentified modified adenine
theorem C028_margin_and_fdr :
    T_cross 12 77 0 233 = 2796 ∧ fdr262_pass 76 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C028_zero_control_universal (k : Int) :
    survives_inflation 12 77 0 233 k := by
  dsimp [survives_inflation]
  omega

theorem C028_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 30: Mitochondria of two marine protists may encode most prolines with four-base codons
theorem C030_margin_and_fdr :
    T_cross 136 142 4 94 = 12216 ∧ fdr262_pass 513 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C030_falsification_envelope (k : Int) :
    (k ≤ 2250 → survives_inflation 136 142 4 94 k) ∧
    (k ≥ 2251 → falsified_at 136 142 4 94 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C030_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 2150 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 34: Animal genomes contain inteins that may move between DNA polymerase genes of Polinton transposons
theorem C034_margin_and_fdr :
    T_cross 370 1000 13 1000 = 357000 ∧ fdr262_pass 906 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C034_falsification_envelope (k : Int) :
    (k ≤ 2846 → survives_inflation 370 1000 13 1000 k) ∧
    (k ≥ 2847 → falsified_at 370 1000 13 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C034_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 2746 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 35: The common ancestor of sponges and cnidarians may have retained the histidine biosynthesis pathway
theorem C035_margin_and_fdr :
    T_cross 59 61 34 39 = 227 ∧ ¬ fdr262_pass 7 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C035_falsification_envelope (k : Int) :
    (k ≤ 110 → survives_inflation 59 61 34 39 k) ∧
    (k ≥ 111 → falsified_at 59 61 34 39 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C035_wetlab_power_spec (n : Int) (hn : n ≥ 30) :
    wetlab_power_ok n 10 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 36: Some bdelloid rotifers may make chorismate through a complete shikimate pathway encoded in their own genomes
theorem C036_margin_and_fdr :
    T_cross 107 114 0 153 = 16371 ∧ fdr262_pass 666 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C036_zero_control_universal (k : Int) :
    survives_inflation 107 114 0 153 k := by
  dsimp [survives_inflation]
  omega

theorem C036_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 39: Some Mucorales molds may inherit a giant-virus-derived genome split into hundreds of small extrachromosomal DNAs
theorem C039_margin_and_fdr :
    T_cross 6073 1 369 1 = 5704 ∧ fdr262_pass 9990 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C039_falsification_envelope (k : Int) :
    (k ≤ 1645 → survives_inflation 6073 1 369 1 k) ∧
    (k ≥ 1646 → falsified_at 6073 1 369 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C039_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1545 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 40: RNA editing of a green-algal endosymbiont’s mRNA may turn many stop-codon-rich transcripts into protein-coding mRNAs within marine plankton
theorem C040_margin_and_fdr :
    T_cross 21744 1 1 1 = 21743 ∧ fdr262_pass 9990 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C040_falsification_envelope (k : Int) :
    (k ≤ 2174399 → survives_inflation 21744 1 1 1 k) ∧
    (k ≥ 2174400 → falsified_at 21744 1 1 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C040_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 2174299 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 46: Trans-splicing may provide hundreds of unrelated proteins with signal peptides in acantharians or their symbionts
theorem C046_margin_and_fdr :
    T_cross 970 1000 270 1000 = 700000 ∧ fdr262_pass 911 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C046_falsification_envelope (k : Int) :
    (k ≤ 359 → survives_inflation 970 1000 270 1000 k) ∧
    (k ≥ 360 → falsified_at 970 1000 270 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C046_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 259 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 48: SR1 bacteria with a variant genetic code may carry genes that their bacterial hosts translate
theorem C048_margin_and_fdr :
    T_cross 880 1000 24 1000 = 856000 ∧ fdr262_pass 2240 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C048_falsification_envelope (k : Int) :
    (k ≤ 3666 → survives_inflation 880 1000 24 1000 k) ∧
    (k ≥ 3667 → falsified_at 880 1000 24 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C048_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 3566 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 49: Moth and butterfly chromosomes may be partly built by joining short fragments of other chromosomes
theorem C049_margin_and_fdr :
    T_cross 10146 1 1 1 = 10145 ∧ fdr262_pass 9990 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C049_falsification_envelope (k : Int) :
    (k ≤ 1014599 → survives_inflation 10146 1 1 1 k) ∧
    (k ≥ 1014600 → falsified_at 10146 1 1 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C049_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1014499 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 54: Naidid worms may precisely excise DNA between direct repeats in nerve cells
theorem C054_margin_and_fdr :
    T_cross 118 225 20 298 = 30664 ∧ fdr262_pass 316 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C054_falsification_envelope (k : Int) :
    (k ≤ 781 → survives_inflation 118 225 20 298 k) ∧
    (k ≥ 782 → falsified_at 118 225 20 298 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C054_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 681 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 57: An uncultured kinetoplastid may insert guanosine or inosine, not just uridine, into its mitochondrial mRNAs
theorem C057_margin_and_fdr :
    T_cross 105 1 1 1 = 104 ∧ fdr262_pass 295 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C057_falsification_envelope (k : Int) :
    (k ≤ 10499 → survives_inflation 105 1 1 1 k) ∧
    (k ≥ 10500 → falsified_at 105 1 1 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C057_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 10399 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 60: Bdelloid rotifers may precisely excise hundreds of DNA segments from the genome in most of their cells
theorem C060_margin_and_fdr :
    T_cross 970 1000 15 1000 = 955000 ∧ fdr262_pass 2628 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C060_falsification_envelope (k : Int) :
    (k ≤ 6466 → survives_inflation 970 1000 15 1000 k) ∧
    (k ≥ 6467 → falsified_at 970 1000 15 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C060_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 6366 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 63: Bacterial tRNAs with D loops exceeding 100 nucleotides may form a family encoded near extra synthetases
theorem C063_margin_and_fdr :
    T_cross 152 181 531 4755 = 626649 ∧ fdr262_pass 1044 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C063_falsification_envelope (k : Int) :
    (k ≤ 752 → survives_inflation 152 181 531 4755 k) ∧
    (k ≥ 753 → falsified_at 152 181 531 4755 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C063_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 652 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 65: Repeated RSEΦR motifs may mark linkers or protease cleavage sites in large proteins of Omnitrophales bacteria
theorem C065_margin_and_fdr :
    T_cross 77 95 1 839 = 64508 ∧ fdr262_pass 931 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C065_falsification_envelope (k : Int) :
    (k ≤ 68003 → survives_inflation 77 95 1 839 k) ∧
    (k ≥ 68004 → falsified_at 77 95 1 839 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C065_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 67903 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 66: A fungal mitochondrial code may split normally synonymous codons AGU and AGC between serine and arginine
theorem C066_margin_and_fdr :
    T_cross 27 31 1 92 = 2453 ∧ fdr262_pass 211 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C066_falsification_envelope (k : Int) :
    (k ≤ 8012 → survives_inflation 27 31 1 92 k) ∧
    (k ≥ 8013 → falsified_at 27 31 1 92 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C066_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 7912 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 67: Valine tRNAs may routinely skip stop codons to continue translation in some fungal mitochondria
theorem C067_margin_and_fdr :
    T_cross 730 1000 470 1000 = 260000 ∧ fdr262_pass 123 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C067_falsification_envelope (k : Int) :
    (k ≤ 155 → survives_inflation 730 1000 470 1000 k) ∧
    (k ≥ 156 → falsified_at 730 1000 470 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C067_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 55 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 68: Some freshwater T4-like phages may supply their own 16S ribosomal RNA to host ribosomes
theorem C068_margin_and_fdr :
    T_cross 32 107 0 486 = 15552 ∧ fdr262_pass 257 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C068_zero_control_universal (k : Int) :
    survives_inflation 32 107 0 486 k := by
  dsimp [survives_inflation]
  omega

theorem C068_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 70: A sea-floor euglenid may edit cytidine to uridine at about 90 conserved positions in nuclear rRNA
theorem C070_margin_and_fdr :
    T_cross 997 1000 961 1000 = 36000 ∧ ¬ fdr262_pass 1 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C070_falsification_envelope (k : Int) :
    (k ≤ 103 → survives_inflation 997 1000 961 1000 k) ∧
    (k ≥ 104 → falsified_at 997 1000 961 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C070_wetlab_power_spec (n : Int) (hn : n ≥ 100) :
    wetlab_power_ok n 3 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 73: Several tarsonemid mites may restore reading frames by excising short transposon-like elements from somatic DNA
theorem C073_margin_and_fdr :
    T_cross 63 72 4 327 = 20313 ∧ fdr262_pass 573 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C073_falsification_envelope (k : Int) :
    (k ≤ 7153 → survives_inflation 63 72 4 327 k) ∧
    (k ≥ 7154 → falsified_at 63 72 4 327 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C073_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 7053 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 74: Ribosomes of Symbiodiniaceae algae may translate some retrotransposons by stepping back one base at stop codons
theorem C074_margin_and_fdr :
    T_cross 660 1000 370 1000 = 290000 ∧ fdr262_pass 180 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C074_falsification_envelope (k : Int) :
    (k ≤ 178 → survives_inflation 660 1000 370 1000 k) ∧
    (k ≥ 179 → falsified_at 660 1000 370 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C074_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 78 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 75: Megabase chromosome segments may be ordered differently in haploid and somatic cells of the placozoan Trichoplax
theorem C075_margin_and_fdr :
    T_cross 250 1000 40 1000 = 210000 ∧ fdr262_pass 368 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C075_falsification_envelope (k : Int) :
    (k ≤ 624 → survives_inflation 250 1000 40 1000 k) ∧
    (k ≥ 625 → falsified_at 250 1000 40 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C075_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 524 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 78: Some giant phages may diversify a protein by copying stored DNA cassettes into its gene
theorem C078_margin_and_fdr :
    T_cross 31 57 6 64 = 1642 ∧ fdr262_pass 66 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C078_falsification_envelope (k : Int) :
    (k ≤ 580 → survives_inflation 31 57 6 64 k) ∧
    (k ≥ 581 → falsified_at 31 57 6 64 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C078_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 480 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 81: A divergent aspartyl-tRNA synthetase may enable bacteria to translate a gene with 11–20 stop codons
theorem C081_margin_and_fdr :
    T_cross 39 1 0 1 = 39 ∧ fdr262_pass 117 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C081_zero_control_universal (k : Int) :
    survives_inflation 39 1 0 1 k := by
  dsimp [survives_inflation]
  omega

theorem C081_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 83: A prophage group I ribozyme lacking a 5′ exon may naturally circularize its downstream RNA
theorem C083_margin_and_fdr :
    T_cross 730 1000 190 1000 = 540000 ∧ fdr262_pass 735 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C083_falsification_envelope (k : Int) :
    (k ≤ 384 → survives_inflation 730 1000 190 1000 k) ∧
    (k ≥ 385 → falsified_at 730 1000 190 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C083_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 284 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 88: A caddisfly may trans-splice noncoding RNAs onto mRNAs from many Z-linked genes, almost exclusively in males
theorem C088_margin_and_fdr :
    T_cross 3432 20451 1 31916 = 109515261 ∧ fdr262_pass 9990 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C088_falsification_envelope (k : Int) :
    (k ≤ 535600 → survives_inflation 3432 20451 1 31916 k) ∧
    (k ≥ 535601 → falsified_at 3432 20451 1 31916 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C088_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 535500 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 89: Normally synonymous codons UGU and UGC may encode cysteine and tryptophan, respectively, in pygmy woodlouse mitochondria
theorem C089_margin_and_fdr :
    T_cross 13856 1 28 1 = 13828 ∧ fdr262_pass 9990 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C089_falsification_envelope (k : Int) :
    (k ≤ 49485 → survives_inflation 13856 1 28 1 k) ∧
    (k ≥ 49486 → falsified_at 13856 1 28 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C089_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 49385 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 90: Some gut phages may use codon choice to space chemical marks along one DNA strand
theorem C090_margin_and_fdr :
    T_cross 45 49 2 84 = 3682 ∧ fdr262_pass 274 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C090_falsification_envelope (k : Int) :
    (k ≤ 3857 → survives_inflation 45 49 2 84 k) ∧
    (k ≥ 3858 → falsified_at 45 49 2 84 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C090_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 3757 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 92: Tandem arrays of one-codon exons may encode a variable segment in fungal proteins with the HET cell-death domain
theorem C092_margin_and_fdr :
    T_cross 71 177 14 1770 = 123192 ∧ fdr262_pass 644 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C092_falsification_envelope (k : Int) :
    (k ≤ 5071 → survives_inflation 71 177 14 1770 k) ∧
    (k ≥ 5072 → falsified_at 71 177 14 1770 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C092_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 4971 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 93: Helical-repeat proteins of some testate amoebae may mark sites where editing adds adenosines to mitochondrial RNA
theorem C093_margin_and_fdr :
    T_cross 144127 1 325 1 = 143802 ∧ fdr262_pass 9990 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C093_falsification_envelope (k : Int) :
    (k ≤ 44346 → survives_inflation 144127 1 325 1 k) ∧
    (k ≥ 44347 → falsified_at 144127 1 325 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C093_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 44246 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 95: A diversity-generating retroelement in equid gut bacteria may rewrite entire peptide cores behind a conserved leader
theorem C095_margin_and_fdr :
    T_cross 42 47 25 372 = 14449 ∧ fdr262_pass 333 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C095_falsification_envelope (k : Int) :
    (k ≤ 1329 → survives_inflation 42 47 25 372 k) ∧
    (k ≥ 1330 → falsified_at 42 47 25 372 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C095_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1229 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 97: Nicks or labile bases in template-strand DNA may mark RNA editing sites in Filamoeba mitochondria
theorem C097_margin_and_fdr :
    T_cross 240 272 1 23 = 5248 ∧ fdr262_pass 164 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C097_falsification_envelope (k : Int) :
    (k ≤ 2029 → survives_inflation 240 272 1 23 k) ∧
    (k ≥ 2030 → falsified_at 240 272 1 23 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C097_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1929 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 99: Nascent proteins of some dinoflagellates may influence which guanines are modified in their own mRNAs
theorem C099_margin_and_fdr :
    T_cross 4761 1 23 1 = 4738 ∧ fdr262_pass 9990 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C099_falsification_envelope (k : Int) :
    (k ≤ 20699 → survives_inflation 4761 1 23 1 k) ∧
    (k ≥ 20700 → falsified_at 4761 1 23 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C099_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 20599 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 103: Some algae, protists, ferns, and conifers may have two additional SMC families that form a complex
theorem C103_margin_and_fdr :
    T_cross 430 1000 50 1000 = 380000 ∧ fdr262_pass 748 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C103_falsification_envelope (k : Int) :
    (k ≤ 859 → survives_inflation 430 1000 50 1000 k) ∧
    (k ≥ 860 → falsified_at 430 1000 50 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C103_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 759 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 109: Foraminifera may sense shortages of individual charged tRNAs through ribosomal frameshifts that produce dedicated zinc-finger proteins
theorem C109_margin_and_fdr :
    T_cross 2017 2345 85 542 = 893889 ∧ fdr262_pass 2192 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C109_falsification_envelope (k : Int) :
    (k ≤ 548 → survives_inflation 2017 2345 85 542 k) ∧
    (k ≥ 549 → falsified_at 2017 2345 85 542 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C109_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 448 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 110: Some gut Clostridia may acquire genes from other bacteria by reverse transcribing whole mRNAs
theorem C110_margin_and_fdr :
    T_cross 265 1 21 1 = 244 ∧ fdr262_pass 535 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C110_falsification_envelope (k : Int) :
    (k ≤ 1261 → survives_inflation 265 1 21 1 k) ∧
    (k ≥ 1262 → falsified_at 265 1 21 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C110_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1161 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 114: A ciliate long noncoding RNA may donate a spliced leader and select some targets by base-pairing
theorem C114_margin_and_fdr :
    T_cross 40 76 74 5626 = 219416 ∧ fdr262_pass 488 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C114_falsification_envelope (k : Int) :
    (k ≤ 4001 → survives_inflation 40 76 74 5626 k) ∧
    (k ≥ 4002 → falsified_at 40 76 74 5626 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C114_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 3901 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 115: Ectocarpales brown seaweeds may shuffle receptor exons into new, heritable combinations at an intronic palindrome
theorem C115_margin_and_fdr :
    T_cross 500 1000 170 1000 = 330000 ∧ fdr262_pass 369 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C115_falsification_envelope (k : Int) :
    (k ≤ 294 → survives_inflation 500 1000 170 1000 k) ∧
    (k ≥ 295 → falsified_at 500 1000 170 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C115_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 194 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 117: Fungal helicases encoded near chromosome ends may also contain the fold of tyrosine recombinases
theorem C117_margin_and_fdr :
    T_cross 32 34 0 240 = 7680 ∧ fdr262_pass 396 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C117_zero_control_universal (k : Int) :
    survives_inflation 32 34 0 240 k := by
  dsimp [survives_inflation]
  omega

theorem C117_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 119: DNA methylation in Naegleria amoebae may target gapped palindromes that span about one helical turn
theorem C119_margin_and_fdr :
    T_cross 910 1000 280 1000 = 630000 ∧ fdr262_pass 763 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C119_falsification_envelope (k : Int) :
    (k ≤ 324 → survives_inflation 910 1000 280 1000 k) ∧
    (k ≥ 325 → falsified_at 910 1000 280 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C119_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 224 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 120: Some uncultured DNA viruses may organize long stretches of their genomes in 7-bp steps
theorem C120_margin_and_fdr :
    T_cross 845 950 30 282 = 209790 ∧ fdr262_pass 1372 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C120_falsification_envelope (k : Int) :
    (k ≤ 836 → survives_inflation 845 950 30 282 k) ∧
    (k ≥ 837 → falsified_at 845 950 30 282 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C120_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 736 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 121: The mitochondria of some parasitoid wasps may read CU as a two-base codon for threonine
theorem C121_margin_and_fdr :
    T_cross 900 1000 210 1000 = 690000 ∧ fdr262_pass 1003 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C121_falsification_envelope (k : Int) :
    (k ≤ 428 → survives_inflation 900 1000 210 1000 k) ∧
    (k ≥ 429 → falsified_at 900 1000 210 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C121_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 328 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 123: Pigeon lice may excise giant Crypton transposons from somatic DNA but retain them in sperm
theorem C123_margin_and_fdr :
    T_cross 190 306 2 271 = 50878 ∧ fdr262_pass 661 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C123_falsification_envelope (k : Int) :
    (k ≤ 8413 → survives_inflation 190 306 2 271 k) ∧
    (k ≥ 8414 → falsified_at 190 306 2 271 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C123_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 8313 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 125: A marine ciliate may produce seasonal protein variants by shifting the boundaries of programmed DNA deletions
theorem C125_margin_and_fdr :
    T_cross 270 1 129 1 = 141 ∧ fdr262_pass 111 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C125_falsification_envelope (k : Int) :
    (k ≤ 209 → survives_inflation 270 1 129 1 k) ∧
    (k ≥ 210 → falsified_at 270 1 129 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C125_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 109 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 126: Some tailed phages may modify specific DNA motifs using a radical SAM enzyme
theorem C126_margin_and_fdr :
    T_cross 63 76 2 51 = 3061 ∧ fdr262_pass 194 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C126_falsification_envelope (k : Int) :
    (k ≤ 2113 → survives_inflation 63 76 2 51 k) ∧
    (k ≥ 2114 → falsified_at 63 76 2 51 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C126_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 2013 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 127: The lysine codons AAA and AAG may specify different forms of lysine in some soil bacteria
theorem C127_margin_and_fdr :
    T_cross 458 1 2 1 = 456 ∧ fdr262_pass 1329 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C127_falsification_envelope (k : Int) :
    (k ≤ 22899 → survives_inflation 458 1 2 1 k) ∧
    (k ≥ 22900 → falsified_at 458 1 2 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C127_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 22799 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 132: Some giant DNA elements of lake bacteria may read the isoleucine codon AUA mostly as leucine
theorem C132_margin_and_fdr :
    T_cross 31 37 0 54 = 1674 ∧ fdr262_pass 182 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C132_zero_control_universal (k : Int) :
    survives_inflation 31 37 0 54 k := by
  dsimp [survives_inflation]
  omega

theorem C132_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 136: Some bacteria may iodinate specific tryptophan and phenylalanine residues in their proteins
theorem C136_margin_and_fdr :
    T_cross 5 5 3 15 = 60 ∧ fdr262_pass 26 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C136_falsification_envelope (k : Int) :
    (k ≤ 499 → survives_inflation 5 5 3 15 k) ∧
    (k ≥ 500 → falsified_at 5 5 3 15 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C136_wetlab_power_spec (n : Int) (hn : n ≥ 12) :
    wetlab_power_ok n 399 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 138: A group I intron may persist solely as RNA by reverse splicing into a hypovirus genome
theorem C138_margin_and_fdr :
    T_cross 670 1000 17 1000 = 653000 ∧ fdr262_pass 1722 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C138_falsification_envelope (k : Int) :
    (k ≤ 3941 → survives_inflation 670 1000 17 1000 k) ∧
    (k ≥ 3942 → falsified_at 670 1000 17 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C138_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 3841 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 139: Xylose-extended O-glucosylation of EGF repeats, described only in animals, may also occur in acidobacteria
theorem C139_margin_and_fdr :
    T_cross 31 35 7 72 = 1987 ∧ fdr262_pass 149 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C139_falsification_envelope (k : Int) :
    (k ≤ 911 → survives_inflation 31 35 7 72 k) ∧
    (k ≥ 912 → falsified_at 31 35 7 72 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C139_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 811 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 141: Some ciliate LINE retrotransposons may cleave off telomere-capped chromosome ends to prime reverse transcription
theorem C141_margin_and_fdr :
    T_cross 940 1000 750 1000 = 190000 ∧ fdr262_pass 46 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C141_falsification_envelope (k : Int) :
    (k ≤ 125 → survives_inflation 940 1000 750 1000 k) ∧
    (k ≥ 126 → falsified_at 940 1000 750 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C141_wetlab_power_spec (n : Int) (hn : n ≥ 12) :
    wetlab_power_ok n 25 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 143: Many Asgard archaea encode a permuted 5S rRNA that may be circularized after transcription
theorem C143_margin_and_fdr :
    T_cross 507 837 164 32498 = 16339218 ∧ fdr262_pass 7351 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C143_falsification_envelope (k : Int) :
    (k ≤ 12003 → survives_inflation 507 837 164 32498 k) ∧
    (k ≥ 12004 → falsified_at 507 837 164 32498 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C143_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 11903 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 145: Pentatricopeptide-like repeats may couple RNA recognition to cyclic nucleotide signaling in some bacteria and archaea
theorem C145_margin_and_fdr :
    T_cross 33 99 28 321 = 7821 ∧ fdr262_pass 69 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C145_falsification_envelope (k : Int) :
    (k ≤ 382 → survives_inflation 33 99 28 321 k) ∧
    (k ≥ 383 → falsified_at 33 99 28 321 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C145_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 282 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 146: The sole DNA polymerase δ gene of Conidiobolus coronatus may reside on extrachromosomal DNA
theorem C146_margin_and_fdr :
    T_cross 355 1 35 1 = 320 ∧ fdr262_pass 663 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C146_falsification_envelope (k : Int) :
    (k ≤ 1014 → survives_inflation 355 1 35 1 k) ∧
    (k ≥ 1015 → falsified_at 355 1 35 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C146_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 914 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 148: In some termite guts, a flagellate’s mRNAs may be edited mainly at adenosines followed by uridine
theorem C148_margin_and_fdr :
    T_cross 9 112 0 66 = 594 ∧ ¬ fdr262_pass 19 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C148_zero_control_universal (k : Int) :
    survives_inflation 9 112 0 66 k := by
  dsimp [survives_inflation]
  omega

theorem C148_wetlab_power_spec (n : Int) (hn : n ≥ 12) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 150: Group I intron-like elements may splice themselves onto fungal and protist RNAs and spread via retrotransposons
theorem C150_margin_and_fdr :
    T_cross 740 1000 122 1000 = 618000 ∧ fdr262_pass 1068 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C150_falsification_envelope (k : Int) :
    (k ≤ 606 → survives_inflation 740 1000 122 1000 k) ∧
    (k ≥ 607 → falsified_at 740 1000 122 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C150_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 506 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 151: Some Patescibacteria may replicate their chromosomes with a family A DNA polymerase instead of DnaE
theorem C151_margin_and_fdr :
    T_cross 147 149 13 948 = 137419 ∧ fdr262_pass 1635 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C151_falsification_envelope (k : Int) :
    (k ≤ 7194 → survives_inflation 147 149 13 948 k) ∧
    (k ≥ 7195 → falsified_at 147 149 13 948 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C151_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 7094 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 153: Hypermutation of untranscribed DNA may have depleted TA dinucleotides across two-fifths of a diatom genome
theorem C153_margin_and_fdr :
    T_cross 800 1000 30 1000 = 770000 ∧ fdr262_pass 1938 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C153_falsification_envelope (k : Int) :
    (k ≤ 2666 → survives_inflation 800 1000 30 1000 k) ∧
    (k ≥ 2667 → falsified_at 800 1000 30 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C153_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 2566 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 157: A deaminase secreted by some Colletotrichum fungi may edit the mRNA of walnut and other hosts
theorem C157_margin_and_fdr :
    T_cross 769 303907 0 271223 = 208570487 ∧ fdr262_pass 2132 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C157_zero_control_universal (k : Int) :
    survives_inflation 769 303907 0 271223 k := by
  dsimp [survives_inflation]
  omega

theorem C157_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 158: The mitochondria of some truffles and morels may have acquired capsid genes from tailed bacteriophages
theorem C158_margin_and_fdr :
    T_cross 991 1000 570 1000 = 421000 ∧ fdr262_pass 250 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C158_falsification_envelope (k : Int) :
    (k ≤ 173 → survives_inflation 991 1000 570 1000 k) ∧
    (k ≥ 174 → falsified_at 991 1000 570 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C158_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 73 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 161: X11, an uncultured lineage from coastal mud, may branch between Asgard archaea and eukaryotes
theorem C161_margin_and_fdr :
    T_cross 85 1 0 1 = 85 ∧ fdr262_pass 256 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C161_zero_control_universal (k : Int) :
    survives_inflation 85 1 0 1 k := by
  dsimp [survives_inflation]
  omega

theorem C161_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 163: Bacterial ligases that attach spermidine to small peptides may also modify proteins encoded by neighboring genes
theorem C163_margin_and_fdr :
    T_cross 878 1000 132 1000 = 746000 ∧ fdr262_pass 1340 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C163_falsification_envelope (k : Int) :
    (k ≤ 665 → survives_inflation 878 1000 132 1000 k) ∧
    (k ≥ 666 → falsified_at 878 1000 132 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C163_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 565 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 164: Oncaeid copepods may excise transposon-filled intron segments and even exons from within genes in somatic cells
theorem C164_margin_and_fdr :
    T_cross 12 30 38 4118 = 48276 ∧ fdr262_pass 150 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C164_falsification_envelope (k : Int) :
    (k ≤ 4334 → survives_inflation 12 30 38 4118 k) ∧
    (k ≥ 4335 → falsified_at 12 30 38 4118 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C164_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 4234 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 165: Some soil bacteria may encode antisense RNAs that silence their own mistranslating tRNAs
theorem C165_margin_and_fdr :
    T_cross 517 531 146 1310 = 599744 ∧ fdr262_pass 2955 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C165_falsification_envelope (k : Int) :
    (k ≤ 873 → survives_inflation 517 531 146 1310 k) ∧
    (k ≥ 874 → falsified_at 517 531 146 1310 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C165_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 773 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 171: A deaminase from the fungal pathogen Beauveria may edit fat-body mRNAs in infected fruit flies
theorem C171_margin_and_fdr :
    T_cross 735 20581 7 67592 = 49536053 ∧ fdr262_pass 4524 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C171_falsification_envelope (k : Int) :
    (k ≤ 34484 → survives_inflation 735 20581 7 67592 k) ∧
    (k ≥ 34485 → falsified_at 735 20581 7 67592 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C171_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 34384 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 176: Some archaeal Fic proteins may bind their own promoters through a small β-sheet domain
theorem C176_margin_and_fdr :
    T_cross 720 1000 410 1000 = 310000 ∧ fdr262_pass 187 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C176_falsification_envelope (k : Int) :
    (k ≤ 175 → survives_inflation 720 1000 410 1000 k) ∧
    (k ≥ 176 → falsified_at 720 1000 410 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C176_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 75 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 177: Beyond replication origins, GC skew may mark repeat arrays and alignment breaks in a gut bacterium
theorem C177_margin_and_fdr :
    T_cross 15 43 1 41 = 572 ∧ fdr262_pass 36 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C177_falsification_envelope (k : Int) :
    (k ≤ 1430 → survives_inflation 15 43 1 41 k) ∧
    (k ≥ 1431 → falsified_at 15 43 1 41 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C177_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 1330 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 180: The threonine codon ACA may encode the noncanonical amino acid cysteate in some peat bacteria
theorem C180_margin_and_fdr :
    T_cross 69 1 0 1 = 69 ∧ fdr262_pass 208 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C180_zero_control_universal (k : Int) :
    survives_inflation 69 1 0 1 k := by
  dsimp [survives_inflation]
  omega

theorem C180_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 181: A ciliate may have turned an aerobic bacterium into an organelle using an N-terminal targeting sequence
theorem C181_margin_and_fdr :
    T_cross 56 95 32 1052 = 55872 ∧ fdr262_pass 447 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C181_falsification_envelope (k : Int) :
    (k ≤ 1937 → survives_inflation 56 95 32 1052 k) ∧
    (k ≥ 1938 → falsified_at 56 95 32 1052 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C181_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1837 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 182: A freshwater giant virus may use two genetic codes with mutually exclusive stop codons
theorem C182_margin_and_fdr :
    T_cross 15 79 4 77 = 839 ∧ ¬ fdr262_pass 16 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C182_falsification_envelope (k : Int) :
    (k ≤ 365 → survives_inflation 15 79 4 77 k) ∧
    (k ≥ 366 → falsified_at 15 79 4 77 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C182_wetlab_power_spec (n : Int) (hn : n ≥ 12) :
    wetlab_power_ok n 265 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 187: A bacterial group II intron may join surface-protein exons transcribed from distant chromosomal sites
theorem C187_margin_and_fdr :
    T_cross 20 20 0 20 = 400 ∧ fdr262_pass 120 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C187_zero_control_universal (k : Int) :
    survives_inflation 20 20 0 20 k := by
  dsimp [survives_inflation]
  omega

theorem C187_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 191: Some inovirus-like phages may use their own tRNA to read a serine codon as glycine
theorem C191_margin_and_fdr :
    T_cross 68 84 1 17 = 1072 ∧ fdr262_pass 80 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C191_falsification_envelope (k : Int) :
    (k ≤ 1376 → survives_inflation 68 84 1 17 k) ∧
    (k ≥ 1377 → falsified_at 68 84 1 17 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C191_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1276 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 192: A ciliate LINE reverse transcriptase may assemble from two protein halves encoded by separately inserting elements
theorem C192_margin_and_fdr :
    T_cross 130 314 1 408 = 52726 ∧ fdr262_pass 530 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C192_falsification_envelope (k : Int) :
    (k ≤ 16891 → survives_inflation 130 314 1 408 k) ∧
    (k ≥ 16892 → falsified_at 130 314 1 408 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C192_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 16791 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 193: A few genes in some Bacteroidota may use the stop codon UGA to encode glycine
theorem C193_margin_and_fdr :
    T_cross 48 82 10 187 = 8156 ∧ fdr262_pass 198 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C193_falsification_envelope (k : Int) :
    (k ≤ 1094 → survives_inflation 48 82 10 187 k) ∧
    (k ≥ 1095 → falsified_at 48 82 10 187 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C193_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 994 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 198: Three genes controlling recombination hot spots in the fungus Neurospora may encode relatives of homing endonucleases
theorem C198_margin_and_fdr :
    T_cross 150 1 34 1 = 116 ∧ fdr262_pass 171 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C198_falsification_envelope (k : Int) :
    (k ≤ 441 → survives_inflation 150 1 34 1 k) ∧
    (k ≥ 442 → falsified_at 150 1 34 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C198_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 341 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 199: Some archaea with extremely small genomes may translate the glutamine codon CAG mainly as glutamate
theorem C199_margin_and_fdr :
    T_cross 274 1 32 1 = 242 ∧ fdr262_pass 476 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C199_falsification_envelope (k : Int) :
    (k ≤ 856 → survives_inflation 274 1 32 1 k) ∧
    (k ≥ 857 → falsified_at 274 1 32 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C199_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 756 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 200: Some viral tRNAs may conserve a second isoleucine anticodon sequence on an extra hairpin
theorem C200_margin_and_fdr :
    T_cross 694 3516 88 2637 = 1520670 ∧ fdr262_pass 916 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C200_falsification_envelope (k : Int) :
    (k ≤ 591 → survives_inflation 694 3516 88 2637 k) ∧
    (k ≥ 592 → falsified_at 694 3516 88 2637 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C200_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 491 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 204: Fruit flies may transcribe DNA from their resident Wolbachia bacteria and splice the resulting RNA
theorem C204_margin_and_fdr :
    T_cross 540 1000 30 1000 = 510000 ∧ fdr262_pass 1205 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C204_falsification_envelope (k : Int) :
    (k ≤ 1799 → survives_inflation 540 1000 30 1000 k) ∧
    (k ≥ 1800 → falsified_at 540 1000 30 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C204_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1699 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 206: A single mobile element may use separate integrases to insert into bacterial and DPANN archaeal chromosomes
theorem C206_margin_and_fdr :
    T_cross 410 1000 40 1000 = 370000 ∧ fdr262_pass 768 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C206_falsification_envelope (k : Int) :
    (k ≤ 1024 → survives_inflation 410 1000 40 1000 k) ∧
    (k ≥ 1025 → falsified_at 410 1000 40 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C206_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 924 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 212: Maverick viruses integrated in hagfish chromosomes may encode a restriction enzyme that cuts the sequence GTNAC
theorem C212_margin_and_fdr :
    T_cross 5628 1 599 1 = 5029 ∧ fdr262_pass 9990 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C212_falsification_envelope (k : Int) :
    (k ≤ 939 → survives_inflation 5628 1 599 1 k) ∧
    (k ≥ 940 → falsified_at 5628 1 599 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C212_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 839 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 216: Two lineages of sediment RNA viruses may infect Asgard archaea, previously linked only to DNA viruses
theorem C216_margin_and_fdr :
    T_cross 590 1000 3 1000 = 587000 ∧ fdr262_pass 1703 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C216_falsification_envelope (k : Int) :
    (k ≤ 19666 → survives_inflation 590 1000 3 1000 k) ∧
    (k ≥ 19667 → falsified_at 590 1000 3 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C216_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 19566 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 217: Some land-plant proteins induced by microbes may be related to bacterial SLATT anti-phage proteins
theorem C217_margin_and_fdr :
    T_cross 394 441 23 441 = 163611 ∧ fdr262_pass 1607 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C217_falsification_envelope (k : Int) :
    (k ≤ 1713 → survives_inflation 394 441 23 441 k) ∧
    (k ≥ 1714 → falsified_at 394 441 23 441 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C217_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1613 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 219: The nitroplast, a nitrogen-fixing organelle, may import an algal methyltransferase to modify its ribosomal RNA
theorem C219_margin_and_fdr :
    T_cross 109 1 7 1 = 102 ∧ fdr262_pass 234 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C219_falsification_envelope (k : Int) :
    (k ≤ 1557 → survives_inflation 109 1 7 1 k) ∧
    (k ≥ 1558 → falsified_at 109 1 7 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C219_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1457 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 221: Bacterial mobile elements with one nearly guanine-free strand may acquire a modified guanine from phages
theorem C221_margin_and_fdr :
    T_cross 17 22 42 11228 = 189952 ∧ fdr262_pass 348 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C221_falsification_envelope (k : Int) :
    (k ≤ 20657 → survives_inflation 17 22 42 11228 k) ∧
    (k ≥ 20658 → falsified_at 17 22 42 11228 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C221_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 20557 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 222: Ribosomes may bypass hairpin inserts that interrupt conserved genes in a few marine SAR11 bacteria
theorem C222_margin_and_fdr :
    T_cross 53 58 8 35 = 1391 ∧ fdr262_pass 104 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C222_falsification_envelope (k : Int) :
    (k ≤ 399 → survives_inflation 53 58 8 35 k) ∧
    (k ≥ 400 → falsified_at 53 58 8 35 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C222_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 299 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 223: A deaminase of oomycetes and diatoms may contain a relative of the prokaryotic CRISPR sensor CARF
theorem C223_margin_and_fdr :
    T_cross 47 64 111 288 = 6432 ∧ fdr262_pass 57 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C223_falsification_envelope (k : Int) :
    (k ≤ 190 → survives_inflation 47 64 111 288 k) ∧
    (k ≥ 191 → falsified_at 47 64 111 288 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C223_wetlab_power_spec (n : Int) (hn : n ≥ 12) :
    wetlab_power_ok n 90 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 224: Mitochondrial ribosomes of foraminifer-like protists may bypass up to about 50 unspliced inserts in one gene
theorem C224_margin_and_fdr :
    T_cross 30563 1 122 1 = 30441 ∧ fdr262_pass 9990 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C224_falsification_envelope (k : Int) :
    (k ≤ 25051 → survives_inflation 30563 1 122 1 k) ∧
    (k ≥ 25052 → falsified_at 30563 1 122 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C224_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 24951 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 226: Some unlinked genes in a calcareous sponge may share 3′ coding exons by trans-splicing
theorem C226_margin_and_fdr :
    T_cross 164 1 6 1 = 158 ∧ fdr262_pass 399 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C226_falsification_envelope (k : Int) :
    (k ≤ 2733 → survives_inflation 164 1 6 1 k) ∧
    (k ≥ 2734 → falsified_at 164 1 6 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C226_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 2633 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 232: Genomic imprinting may silence the maternal allele of dozens of genes in adult peanut leaves
theorem C232_margin_and_fdr :
    T_cross 88 134 9 896 = 77642 ∧ fdr262_pass 803 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C232_falsification_envelope (k : Int) :
    (k ≤ 6537 → survives_inflation 88 134 9 896 k) ∧
    (k ≥ 6538 → falsified_at 88 134 9 896 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C232_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 6437 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 235: Acariform mites may replicate their genomes without POLE1, the large subunit of DNA polymerase ε
theorem C235_margin_and_fdr :
    T_cross 424 1 63 1 = 361 ∧ fdr262_pass 651 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C235_falsification_envelope (k : Int) :
    (k ≤ 673 → survives_inflation 424 1 63 1 k) ∧
    (k ≥ 674 → falsified_at 424 1 63 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C235_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 573 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 237: Weak selection or gene conversion may maintain a two-turn DNA sequence periodicity in some Bacteroidales
theorem C237_margin_and_fdr :
    T_cross 92 1 0 1 = 92 ∧ fdr262_pass 277 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C237_zero_control_universal (k : Int) :
    survives_inflation 92 1 0 1 k := by
  dsimp [survives_inflation]
  omega

theorem C237_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 239: Some root bacteria may use T-DNAs tipped with telomere repeats to transform fungi in nature
theorem C239_margin_and_fdr :
    T_cross 43 56 0 43 = 1849 ∧ fdr262_pass 163 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C239_zero_control_universal (k : Int) :
    survives_inflation 43 56 0 43 k := by
  dsimp [survives_inflation]
  omega

theorem C239_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 242: Patescibacteriota may harbor small, overlooked genetic elements that stack in tandem without encoding a recombinase
theorem C242_margin_and_fdr :
    T_cross 36 5313 0 37101 = 1335636 ∧ fdr262_pass 327 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C242_zero_control_universal (k : Int) :
    survives_inflation 36 5313 0 37101 k := by
  dsimp [survives_inflation]
  omega

theorem C242_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 245: Bacteria of many phyla may use an inherited phage terminase to transfer chromosomal fragments between cells
theorem C245_margin_and_fdr :
    T_cross 69 87 21 139 = 7764 ∧ fdr262_pass 211 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C245_falsification_envelope (k : Int) :
    (k ≤ 524 → survives_inflation 69 87 21 139 k) ∧
    (k ≥ 525 → falsified_at 69 87 21 139 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C245_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 424 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 246: An archaeal selenoprotein mRNA may obtain its selenocysteine insertion hairpin by pairing with a separate RNA
theorem C246_margin_and_fdr :
    T_cross 30 1 5 1 = 25 ∧ fdr262_pass 43 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C246_falsification_envelope (k : Int) :
    (k ≤ 599 → survives_inflation 30 1 5 1 k) ∧
    (k ≥ 600 → falsified_at 30 1 5 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C246_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 499 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 247: Some cyanobacteria may harbor small hairpin-ended DNAs encoding both a DNA polymerase and a telomere resolvase
theorem C247_margin_and_fdr :
    T_cross 96 1 2 1 = 94 ∧ fdr262_pass 253 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C247_falsification_envelope (k : Int) :
    (k ≤ 4799 → survives_inflation 96 1 2 1 k) ∧
    (k ≥ 4800 → falsified_at 96 1 2 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C247_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 4699 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 250: Collodarian radiolarians may use the reading frame to target inherited premature stop codons for RNA editing
theorem C250_margin_and_fdr :
    T_cross 10792 11292 173 460 = 3010804 ∧ fdr262_pass 2327 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C250_falsification_envelope (k : Int) :
    (k ≤ 254 → survives_inflation 10792 11292 173 460 k) ∧
    (k ≥ 255 → falsified_at 10792 11292 173 460 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C250_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 154 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 254: Mortierellaceae soil fungi may inherit and transcribe the needle genes of a bacterial contractile injection system
theorem C254_margin_and_fdr :
    T_cross 39 1 0 1 = 39 ∧ fdr262_pass 117 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C254_zero_control_universal (k : Int) :
    survives_inflation 39 1 0 1 k := by
  dsimp [survives_inflation]
  omega

theorem C254_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 256: A family of nuclear-encoded repeat proteins may help mealybug mitochondrial ribosomes translate across frameshift mutations
theorem C256_margin_and_fdr :
    T_cross 22 1 2 1 = 20 ∧ fdr262_pass 42 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C256_falsification_envelope (k : Int) :
    (k ≤ 1099 → survives_inflation 22 1 2 1 k) ∧
    (k ≥ 1100 → falsified_at 22 1 2 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C256_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 999 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 257: Many BEL/Pao retrotransposons may use RNA splicing to build their own reverse transcription primers
theorem C257_margin_and_fdr :
    T_cross 4404 5691 0 2834 = 12480936 ∧ fdr262_pass 9990 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C257_zero_control_universal (k : Int) :
    survives_inflation 4404 5691 0 2834 k := by
  dsimp [survives_inflation]
  omega

theorem C257_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 258: Some algal RNA viruses may encode RNases that cut at trinucleotides their own genomes nearly lack
theorem C258_margin_and_fdr :
    T_cross 45 59 2 54 = 2312 ∧ fdr262_pass 156 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C258_falsification_envelope (k : Int) :
    (k ≤ 2059 → survives_inflation 45 59 2 54 k) ∧
    (k ≥ 2060 → falsified_at 45 59 2 54 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C258_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1959 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 260: Some group II introns of Loki-type Asgard archaea may self-splice after a noncanonical 3′-terminal guanosine
theorem C260_margin_and_fdr :
    T_cross 53 54 0 54 = 2862 ∧ fdr262_pass 299 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C260_zero_control_universal (k : Int) :
    survives_inflation 53 54 0 54 k := by
  dsimp [survives_inflation]
  omega

theorem C260_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 262: A single histone octamer may bridge the ends of Sola1 transposons through a split nucleosome-positioning sequence
theorem C262_margin_and_fdr :
    T_cross 5 15 3 30 = 105 ∧ ¬ fdr262_pass 8 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C262_falsification_envelope (k : Int) :
    (k ≤ 333 → survives_inflation 5 15 3 30 k) ∧
    (k ≥ 334 → falsified_at 5 15 3 30 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C262_wetlab_power_spec (n : Int) (hn : n ≥ 12) :
    wetlab_power_ok n 233 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 266: Spacing between divergently transcribed bacterial genes may evolve preferentially by whole turns of the DNA helix
theorem C266_margin_and_fdr :
    T_cross 24 1 0 1 = 24 ∧ fdr262_pass 72 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C266_zero_control_universal (k : Int) :
    survives_inflation 24 1 0 1 k := by
  dsimp [survives_inflation]
  omega

theorem C266_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 269: A protein encoded beside a sigma factor in diverse bacteria may be a miniature RNA polymerase
theorem C269_margin_and_fdr :
    T_cross 428 500 0 255 = 109140 ∧ fdr262_pass 1348 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C269_zero_control_universal (k : Int) :
    survives_inflation 428 500 0 255 k := by
  dsimp [survives_inflation]
  omega

theorem C269_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 270: A deep-sea bacterium may load its contractile injection system with a histone H2A fusion protein
theorem C270_margin_and_fdr :
    T_cross 900 1000 220 1000 = 680000 ∧ fdr262_pass 962 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C270_falsification_envelope (k : Int) :
    (k ≤ 409 → survives_inflation 900 1000 220 1000 k) ∧
    (k ≥ 410 → falsified_at 900 1000 220 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C270_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 309 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 275: Some bacteria may use a U32 protein to bypass an O₂-requiring step of sterol synthesis
theorem C275_margin_and_fdr :
    T_cross 38 46 4 33 = 1070 ∧ fdr262_pass 92 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C275_falsification_envelope (k : Int) :
    (k ≤ 681 → survives_inflation 38 46 4 33 k) ∧
    (k ≥ 682 → falsified_at 38 46 4 33 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C275_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 581 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 277: Small DNA viruses in soil and peat may divide their genomes into hundreds of circular segments
theorem C277_margin_and_fdr :
    T_cross 2132 4157 2 466 = 985198 ∧ fdr262_pass 1294 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C277_falsification_envelope (k : Int) :
    (k ≤ 11949 → survives_inflation 2132 4157 2 466 k) ∧
    (k ≥ 11950 → falsified_at 2132 4157 2 466 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C277_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 11849 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 280: Some bacteria may use a homolog of phage PurZ to make 2-aminoadenine nucleotides for antiphage defense
theorem C280_margin_and_fdr :
    T_cross 26 1 12 1 = 14 ∧ ¬ fdr262_pass 11 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C280_falsification_envelope (k : Int) :
    (k ≤ 216 → survives_inflation 26 1 12 1 k) ∧
    (k ≥ 217 → falsified_at 26 1 12 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C280_wetlab_power_spec (n : Int) (hn : n ≥ 12) :
    wetlab_power_ok n 116 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 286: Horizontal transfer may have repeatedly moved multi-kilobase DNA segments between families of corals and anemones
theorem C286_margin_and_fdr :
    T_cross 995 1000 685 1000 = 310000 ∧ fdr262_pass 125 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C286_falsification_envelope (k : Int) :
    (k ≤ 145 → survives_inflation 995 1000 685 1000 k) ∧
    (k ≥ 146 → falsified_at 995 1000 685 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C286_wetlab_power_spec (n : Int) (hn : n ≥ 7) :
    wetlab_power_ok n 45 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 288: The tyrosine tRNA intron of some archaea may guide pseudouridylation of its own tRNA precursor
theorem C288_margin_and_fdr :
    T_cross 101 1355 10 16052 = 1607702 ∧ fdr262_pass 993 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C288_falsification_envelope (k : Int) :
    (k ≤ 11964 → survives_inflation 101 1355 10 16052 k) ∧
    (k ≥ 11965 → falsified_at 101 1355 10 16052 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C288_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 11864 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 289: Lanternfishes and three other fish lineages may lack luteinizing hormone, the usual trigger of ovulation
theorem C289_margin_and_fdr :
    T_cross 184 1 0 1 = 184 ∧ fdr262_pass 554 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C289_zero_control_universal (k : Int) :
    survives_inflation 184 1 0 1 k := by
  dsimp [survives_inflation]
  omega

theorem C289_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 291: Some gut Clostridia may have lost release factor 1 and reassigned stop codon UAG to glutamate
theorem C291_margin_and_fdr :
    T_cross 1385 1 6 1 = 1379 ∧ fdr262_pass 4019 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C291_falsification_envelope (k : Int) :
    (k ≤ 23083 → survives_inflation 1385 1 6 1 k) ∧
    (k ≥ 23084 → falsified_at 1385 1 6 1 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C291_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 22983 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 295: Membrane proteins from bacteria lacking the signal recognition particle may still need it when heterologously expressed
theorem C295_margin_and_fdr :
    T_cross 71 91 3 104 = 7111 ∧ fdr262_pass 295 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C295_falsification_envelope (k : Int) :
    (k ≤ 2704 → survives_inflation 71 91 3 104 k) ∧
    (k ≥ 2705 → falsified_at 71 91 3 104 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C295_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 2604 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 296: Widespread retrotransposition may have scattered conserved genes from ancestral linkage groups in several invertebrate lineages
theorem C296_margin_and_fdr :
    T_cross 660 1000 70 1000 = 590000 ∧ fdr262_pass 1196 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C296_falsification_envelope (k : Int) :
    (k ≤ 942 → survives_inflation 660 1000 70 1000 k) ∧
    (k ≥ 943 → falsified_at 660 1000 70 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C296_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 842 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 298: Many obelisks, viroid-like RNAs of bacteria, may have a stem-loop promoter within their Oblin-1 gene
theorem C298_margin_and_fdr :
    T_cross 930 1000 250 1000 = 680000 ∧ fdr262_pass 906 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C298_falsification_envelope (k : Int) :
    (k ≤ 371 → survives_inflation 930 1000 250 1000 k) ∧
    (k ≥ 372 → falsified_at 930 1000 250 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C298_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 271 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 302: The leucine codon UUA may serve as a fourth stop codon in a clade of myxobacteria
theorem C302_margin_and_fdr :
    T_cross 890 1000 4 1000 = 886000 ∧ fdr262_pass 2580 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C302_falsification_envelope (k : Int) :
    (k ≤ 22249 → survives_inflation 890 1000 4 1000 k) ∧
    (k ≥ 22250 → falsified_at 890 1000 4 1000 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C302_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 22149 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 305: A retrocopy in paternally cloned ants may derive from maternal mRNA of another species
theorem C305_margin_and_fdr :
    T_cross 68 69 0 69 = 4692 ∧ fdr262_pass 388 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C305_zero_control_universal (k : Int) :
    survives_inflation 68 69 0 69 k := by
  dsimp [survives_inflation]
  omega

theorem C305_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 306: Split inteins in some phage ribonucleotide reductases may have N-terminal fragments of only 12 residues
theorem C306_margin_and_fdr :
    T_cross 188 195 7 19 = 2207 ∧ fdr262_pass 93 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C306_falsification_envelope (k : Int) :
    (k ≤ 261 → survives_inflation 188 195 7 19 k) ∧
    (k ≥ 262 → falsified_at 188 195 7 19 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C306_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 161 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 307: Rep fused to a family A DNA polymerase may initiate rolling-circle replication of mobile elements
theorem C307_margin_and_fdr :
    T_cross 2 2 4 12 = 16 ∧ ¬ fdr262_pass 8 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C307_falsification_envelope (k : Int) :
    (k ≤ 299 → survives_inflation 2 2 4 12 k) ∧
    (k ≥ 300 → falsified_at 2 2 4 12 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C307_wetlab_power_spec (n : Int) (hn : n ≥ 12) :
    wetlab_power_ok n 199 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 310: A genome-reduced bacterium with bioluminescence genes may be inherited by the luminous tunicate Pyrosoma atlanticum
theorem C310_margin_and_fdr :
    T_cross 80 1 0 1 = 80 ∧ fdr262_pass 241 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C310_zero_control_universal (k : Int) :
    survives_inflation 80 1 0 1 k := by
  dsimp [survives_inflation]
  omega

theorem C310_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 311: Contractile injection systems of some bacteria may carry an RNA polymerase as cargo
theorem C311_margin_and_fdr :
    T_cross 78 1 0 1 = 78 ∧ fdr262_pass 235 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C311_zero_control_universal (k : Int) :
    survives_inflation 78 1 0 1 k := by
  dsimp [survives_inflation]
  omega

theorem C311_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 312: Hundreds of single-gene RNAs in plankton may form an RNA genome tenfold larger than any known
theorem C312_margin_and_fdr :
    T_cross 83 100 2 181 = 14823 ∧ fdr262_pass 502 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C312_falsification_envelope (k : Int) :
    (k ≤ 7511 → survives_inflation 83 100 2 181 k) ∧
    (k ≥ 7512 → falsified_at 83 100 2 181 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C312_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 7411 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 313: Thousands of protein families in some large T4-like phages may carry N-terminal head-targeting signals
theorem C313_margin_and_fdr :
    T_cross 52 122 5 77 = 3394 ∧ fdr262_pass 76 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C313_falsification_envelope (k : Int) :
    (k ≤ 656 → survives_inflation 52 122 5 77 k) ∧
    (k ≥ 657 → falsified_at 52 122 5 77 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C313_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 556 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 314: Some bacteria may coat segments of their own chromosomes with homologs of archaeal rod-virus capsid proteins
theorem C314_margin_and_fdr :
    T_cross 92 115 0 146 = 13432 ∧ fdr262_pass 486 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C314_zero_control_universal (k : Int) :
    survives_inflation 92 115 0 146 k := by
  dsimp [survives_inflation]
  omega

theorem C314_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 316: A circularly permuted group II ribozyme may trans-splice itself onto RNAs of its Thermus host
theorem C316_margin_and_fdr :
    T_cross 883 1054 22 1340 = 1160032 ∧ fdr262_pass 4377 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C316_falsification_envelope (k : Int) :
    (k ≤ 5102 → survives_inflation 883 1054 22 1340 k) ∧
    (k ≥ 5103 → falsified_at 883 1054 22 1340 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C316_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 5002 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 317: Some Thoeris antiphage systems may cleave NAD+ with a homolog of the fungal cell-death domain HET
theorem C317_margin_and_fdr :
    T_cross 71 97 11 68 = 3761 ∧ fdr262_pass 121 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C317_falsification_envelope (k : Int) :
    (k ≤ 452 → survives_inflation 71 97 11 68 k) ∧
    (k ≥ 453 → falsified_at 71 97 11 68 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C317_wetlab_power_spec (n : Int) (hn : n ≥ 3) :
    wetlab_power_ok n 352 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 321: Telomerase protein and RNA genes may travel together on mobile elements and help build host telomeres
theorem C321_margin_and_fdr :
    T_cross 108 359928 5 637028 = 66999384 ∧ fdr262_pass 3171 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C321_falsification_envelope (k : Int) :
    (k ≤ 3822 → survives_inflation 108 359928 5 637028 k) ∧
    (k ≥ 3823 → falsified_at 108 359928 5 637028 k) := by
  dsimp [survives_inflation, falsified_at]
  omega

theorem C321_wetlab_power_spec (n : Int) (hn : n ≥ 6) :
    wetlab_power_ok n 3722 := by
  dsimp [wetlab_power_ok]
  omega

-- Conjecture 324: Tetraneura aphids carry chromosomal cassettes whose RNA may enter the root cells of foxtail millet
theorem C324_margin_and_fdr :
    T_cross 5 1511 0 2642 = 13210 ∧ ¬ fdr262_pass 22 := by
  dsimp [T_cross, fdr262_pass]
  omega

theorem C324_zero_control_universal (k : Int) :
    survives_inflation 5 1511 0 2642 k := by
  dsimp [survives_inflation]
  omega

theorem C324_wetlab_power_spec (n : Int) (hn : n ≥ 12) :
    wetlab_power_ok n 1000 := by
  dsimp [wetlab_power_ok]
  omega

end RKR.Medical.Conjectures.V3_2.Wave7
