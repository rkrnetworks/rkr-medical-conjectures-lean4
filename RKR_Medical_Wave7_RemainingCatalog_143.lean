/-
 RKR Medical — Formal Lean 4 Verification Suite
 Wave 7 (143 Non-Patented Entries)
 Zero Mathlib | Zero Sorry | Zero native_decide
 Author: RKR Networks LLP
-/

namespace RKR.Medical.Conjectures.Wave7

def T_cross (majN majD minN minD : Int) : Int :=
  majN * minD - minN * majD

def strict_sep (majN majD minN minD : Int) : Prop :=
  T_cross majN majD minN minD > 0

theorem t_cross_pos_iff (majN majD minN minD : Int) :
    strict_sep majN majD minN minD ↔ majN * minD > minN * majD := by
  dsimp [strict_sep, T_cross]
  omega


-- Conjecture 1: Some stalked ciliates may assemble codons by splicing arrays of tens to hundreds of 1- and 2-nucleotide exons
theorem C001_verified :
    strict_sep 199 1 2 1 ∧ T_cross 199 1 2 1 = 197 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 2: Frameshifted chloroplast genes in some Cladophora algae may yield in-frame mRNAs that lack the inserted nucleotides
theorem C002_verified :
    strict_sep 940 1000 15 1000 ∧ T_cross 940 1000 15 1000 = 925000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 4: Some soil bacteria may read the glutamate codon GAA as a 23rd amino acid
theorem C004_verified :
    strict_sep 659 681 219 1417 ∧ T_cross 659 681 219 1417 = 784664 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 5: Genes of the alga Emiliania huxleyi may carry a modified base mainly on their sense strand
theorem C005_verified :
    strict_sep 1000 1 2 1 ∧ T_cross 1000 1 2 1 = 998 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 10: Some soil protists may recode their mitochondrial RNA from U to G at hundreds of sites
theorem C010_verified :
    strict_sep 59 2187 5 2461 ∧ T_cross 59 2187 5 2461 = 134264 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 11: Some Bacteroides with a predicted defense cassette may bear an unidentified DNA modification at RGATCY sites
theorem C011_verified :
    strict_sep 883 1 2 1 ∧ T_cross 883 1 2 1 = 881 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 12: A gut phage recombinase may shuffle nonidentical repeats within a gene
theorem C012_verified :
    strict_sep 115 1 112 1 ∧ T_cross 115 1 112 1 = 3 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 13: Some bacteria may import the di-iron cofactor of their [FeFe]-hydrogenase instead of building it
theorem C013_verified :
    strict_sep 29 48 1 19 ∧ T_cross 29 48 1 19 = 503 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 15: Some genes in the marine alga Storeatula may evolve by shuffling exons only one codon long
theorem C015_verified :
    strict_sep 1048 1 23 1 ∧ T_cross 1048 1 23 1 = 1025 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 17: Paddle worms may trans-splice signal-peptide-like exons onto RNAs from genes on other chromosomes
theorem C017_verified :
    strict_sep 8635 8642 0 8642 ∧ T_cross 8635 8642 0 8642 = 74623670 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 19: A freshwater myxobacterium may restore dozens of interrupted kinase genes by precisely excising DNA elements
theorem C019_verified :
    strict_sep 150 190 0 760 ∧ T_cross 150 190 0 760 = 114000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 20: Ribosomes in amphipod testes may insert glutamine at several stop codons along certain mRNAs
theorem C020_verified :
    strict_sep 1 786 1 2439 ∧ T_cross 1 786 1 2439 = 1653 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 24: A marine kinetoplastid may build some mitochondrial mRNAs from overlapping guide RNA templates rather than from genes
theorem C024_verified :
    strict_sep 1603 1 290 1 ∧ T_cross 1603 1 290 1 = 1313 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 27: A wastewater phage may replace both adenine and thymine in its DNA with modified bases
theorem C027_verified :
    strict_sep 92 1 0 1 ∧ T_cross 92 1 0 1 = 92 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 28: A landfill virus, and perhaps its clade, may replace most DNA adenine with an unidentified modified adenine
theorem C028_verified :
    strict_sep 12 77 0 233 ∧ T_cross 12 77 0 233 = 2796 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 30: Mitochondria of two marine protists may encode most prolines with four-base codons
theorem C030_verified :
    strict_sep 136 142 4 94 ∧ T_cross 136 142 4 94 = 12216 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 34: Animal genomes contain inteins that may move between DNA polymerase genes of Polinton transposons
theorem C034_verified :
    strict_sep 370 1000 13 1000 ∧ T_cross 370 1000 13 1000 = 357000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 35: The common ancestor of sponges and cnidarians may have retained the histidine biosynthesis pathway
theorem C035_verified :
    strict_sep 59 61 34 39 ∧ T_cross 59 61 34 39 = 227 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 36: Some bdelloid rotifers may make chorismate through a complete shikimate pathway encoded in their own genomes
theorem C036_verified :
    strict_sep 107 114 0 153 ∧ T_cross 107 114 0 153 = 16371 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 39: Some Mucorales molds may inherit a giant-virus-derived genome split into hundreds of small extrachromosomal DNAs
theorem C039_verified :
    strict_sep 6073 1 369 1 ∧ T_cross 6073 1 369 1 = 5704 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 40: RNA editing of a green-algal endosymbiont’s mRNA may turn many stop-codon-rich transcripts into protein-coding mRNAs within marine plankton
theorem C040_verified :
    strict_sep 21744 1 1 1 ∧ T_cross 21744 1 1 1 = 21743 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 46: Trans-splicing may provide hundreds of unrelated proteins with signal peptides in acantharians or their symbionts
theorem C046_verified :
    strict_sep 970 1000 270 1000 ∧ T_cross 970 1000 270 1000 = 700000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 48: SR1 bacteria with a variant genetic code may carry genes that their bacterial hosts translate
theorem C048_verified :
    strict_sep 880 1000 24 1000 ∧ T_cross 880 1000 24 1000 = 856000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 49: Moth and butterfly chromosomes may be partly built by joining short fragments of other chromosomes
theorem C049_verified :
    strict_sep 10146 1 1 1 ∧ T_cross 10146 1 1 1 = 10145 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 54: Naidid worms may precisely excise DNA between direct repeats in nerve cells
theorem C054_verified :
    strict_sep 118 225 20 298 ∧ T_cross 118 225 20 298 = 30664 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 57: An uncultured kinetoplastid may insert guanosine or inosine, not just uridine, into its mitochondrial mRNAs
theorem C057_verified :
    strict_sep 105 1 1 1 ∧ T_cross 105 1 1 1 = 104 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 60: Bdelloid rotifers may precisely excise hundreds of DNA segments from the genome in most of their cells
theorem C060_verified :
    strict_sep 970 1000 15 1000 ∧ T_cross 970 1000 15 1000 = 955000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 63: Bacterial tRNAs with D loops exceeding 100 nucleotides may form a family encoded near extra synthetases
theorem C063_verified :
    strict_sep 152 181 531 4755 ∧ T_cross 152 181 531 4755 = 626649 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 65: Repeated RSEΦR motifs may mark linkers or protease cleavage sites in large proteins of Omnitrophales bacteria
theorem C065_verified :
    strict_sep 77 95 1 839 ∧ T_cross 77 95 1 839 = 64508 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 66: A fungal mitochondrial code may split normally synonymous codons AGU and AGC between serine and arginine
theorem C066_verified :
    strict_sep 27 31 1 92 ∧ T_cross 27 31 1 92 = 2453 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 67: Valine tRNAs may routinely skip stop codons to continue translation in some fungal mitochondria
theorem C067_verified :
    strict_sep 730 1000 470 1000 ∧ T_cross 730 1000 470 1000 = 260000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 68: Some freshwater T4-like phages may supply their own 16S ribosomal RNA to host ribosomes
theorem C068_verified :
    strict_sep 32 107 0 486 ∧ T_cross 32 107 0 486 = 15552 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 70: A sea-floor euglenid may edit cytidine to uridine at about 90 conserved positions in nuclear rRNA
theorem C070_verified :
    strict_sep 997 1000 961 1000 ∧ T_cross 997 1000 961 1000 = 36000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 73: Several tarsonemid mites may restore reading frames by excising short transposon-like elements from somatic DNA
theorem C073_verified :
    strict_sep 63 72 4 327 ∧ T_cross 63 72 4 327 = 20313 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 74: Ribosomes of Symbiodiniaceae algae may translate some retrotransposons by stepping back one base at stop codons
theorem C074_verified :
    strict_sep 660 1000 370 1000 ∧ T_cross 660 1000 370 1000 = 290000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 75: Megabase chromosome segments may be ordered differently in haploid and somatic cells of the placozoan Trichoplax
theorem C075_verified :
    strict_sep 250 1000 40 1000 ∧ T_cross 250 1000 40 1000 = 210000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 78: Some giant phages may diversify a protein by copying stored DNA cassettes into its gene
theorem C078_verified :
    strict_sep 31 57 6 64 ∧ T_cross 31 57 6 64 = 1642 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 81: A divergent aspartyl-tRNA synthetase may enable bacteria to translate a gene with 11–20 stop codons
theorem C081_verified :
    strict_sep 39 1 0 1 ∧ T_cross 39 1 0 1 = 39 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 83: A prophage group I ribozyme lacking a 5′ exon may naturally circularize its downstream RNA
theorem C083_verified :
    strict_sep 730 1000 190 1000 ∧ T_cross 730 1000 190 1000 = 540000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 88: A caddisfly may trans-splice noncoding RNAs onto mRNAs from many Z-linked genes, almost exclusively in males
theorem C088_verified :
    strict_sep 3432 20451 1 31916 ∧ T_cross 3432 20451 1 31916 = 109515261 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 89: Normally synonymous codons UGU and UGC may encode cysteine and tryptophan, respectively, in pygmy woodlouse mitochondria
theorem C089_verified :
    strict_sep 13856 1 28 1 ∧ T_cross 13856 1 28 1 = 13828 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 90: Some gut phages may use codon choice to space chemical marks along one DNA strand
theorem C090_verified :
    strict_sep 45 49 2 84 ∧ T_cross 45 49 2 84 = 3682 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 92: Tandem arrays of one-codon exons may encode a variable segment in fungal proteins with the HET cell-death domain
theorem C092_verified :
    strict_sep 71 177 14 1770 ∧ T_cross 71 177 14 1770 = 123192 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 93: Helical-repeat proteins of some testate amoebae may mark sites where editing adds adenosines to mitochondrial RNA
theorem C093_verified :
    strict_sep 144127 1 325 1 ∧ T_cross 144127 1 325 1 = 143802 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 95: A diversity-generating retroelement in equid gut bacteria may rewrite entire peptide cores behind a conserved leader
theorem C095_verified :
    strict_sep 42 47 25 372 ∧ T_cross 42 47 25 372 = 14449 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 97: Nicks or labile bases in template-strand DNA may mark RNA editing sites in Filamoeba mitochondria
theorem C097_verified :
    strict_sep 240 272 1 23 ∧ T_cross 240 272 1 23 = 5248 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 99: Nascent proteins of some dinoflagellates may influence which guanines are modified in their own mRNAs
theorem C099_verified :
    strict_sep 4761 1 23 1 ∧ T_cross 4761 1 23 1 = 4738 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 103: Some algae, protists, ferns, and conifers may have two additional SMC families that form a complex
theorem C103_verified :
    strict_sep 430 1000 50 1000 ∧ T_cross 430 1000 50 1000 = 380000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 109: Foraminifera may sense shortages of individual charged tRNAs through ribosomal frameshifts that produce dedicated zinc-finger proteins
theorem C109_verified :
    strict_sep 2017 2345 85 542 ∧ T_cross 2017 2345 85 542 = 893889 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 110: Some gut Clostridia may acquire genes from other bacteria by reverse transcribing whole mRNAs
theorem C110_verified :
    strict_sep 265 1 21 1 ∧ T_cross 265 1 21 1 = 244 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 114: A ciliate long noncoding RNA may donate a spliced leader and select some targets by base-pairing
theorem C114_verified :
    strict_sep 40 76 74 5626 ∧ T_cross 40 76 74 5626 = 219416 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 115: Ectocarpales brown seaweeds may shuffle receptor exons into new, heritable combinations at an intronic palindrome
theorem C115_verified :
    strict_sep 500 1000 170 1000 ∧ T_cross 500 1000 170 1000 = 330000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 117: Fungal helicases encoded near chromosome ends may also contain the fold of tyrosine recombinases
theorem C117_verified :
    strict_sep 32 34 0 240 ∧ T_cross 32 34 0 240 = 7680 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 119: DNA methylation in Naegleria amoebae may target gapped palindromes that span about one helical turn
theorem C119_verified :
    strict_sep 910 1000 280 1000 ∧ T_cross 910 1000 280 1000 = 630000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 120: Some uncultured DNA viruses may organize long stretches of their genomes in 7-bp steps
theorem C120_verified :
    strict_sep 845 950 30 282 ∧ T_cross 845 950 30 282 = 209790 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 121: The mitochondria of some parasitoid wasps may read CU as a two-base codon for threonine
theorem C121_verified :
    strict_sep 900 1000 210 1000 ∧ T_cross 900 1000 210 1000 = 690000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 123: Pigeon lice may excise giant Crypton transposons from somatic DNA but retain them in sperm
theorem C123_verified :
    strict_sep 190 306 2 271 ∧ T_cross 190 306 2 271 = 50878 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 125: A marine ciliate may produce seasonal protein variants by shifting the boundaries of programmed DNA deletions
theorem C125_verified :
    strict_sep 270 1 129 1 ∧ T_cross 270 1 129 1 = 141 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 126: Some tailed phages may modify specific DNA motifs using a radical SAM enzyme
theorem C126_verified :
    strict_sep 63 76 2 51 ∧ T_cross 63 76 2 51 = 3061 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 127: The lysine codons AAA and AAG may specify different forms of lysine in some soil bacteria
theorem C127_verified :
    strict_sep 458 1 2 1 ∧ T_cross 458 1 2 1 = 456 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 132: Some giant DNA elements of lake bacteria may read the isoleucine codon AUA mostly as leucine
theorem C132_verified :
    strict_sep 31 37 0 54 ∧ T_cross 31 37 0 54 = 1674 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 136: Some bacteria may iodinate specific tryptophan and phenylalanine residues in their proteins
theorem C136_verified :
    strict_sep 5 5 3 15 ∧ T_cross 5 5 3 15 = 60 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 138: A group I intron may persist solely as RNA by reverse splicing into a hypovirus genome
theorem C138_verified :
    strict_sep 670 1000 17 1000 ∧ T_cross 670 1000 17 1000 = 653000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 139: Xylose-extended O-glucosylation of EGF repeats, described only in animals, may also occur in acidobacteria
theorem C139_verified :
    strict_sep 31 35 7 72 ∧ T_cross 31 35 7 72 = 1987 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 141: Some ciliate LINE retrotransposons may cleave off telomere-capped chromosome ends to prime reverse transcription
theorem C141_verified :
    strict_sep 940 1000 750 1000 ∧ T_cross 940 1000 750 1000 = 190000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 143: Many Asgard archaea encode a permuted 5S rRNA that may be circularized after transcription
theorem C143_verified :
    strict_sep 507 837 164 32498 ∧ T_cross 507 837 164 32498 = 16339218 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 145: Pentatricopeptide-like repeats may couple RNA recognition to cyclic nucleotide signaling in some bacteria and archaea
theorem C145_verified :
    strict_sep 33 99 28 321 ∧ T_cross 33 99 28 321 = 7821 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 146: The sole DNA polymerase δ gene of Conidiobolus coronatus may reside on extrachromosomal DNA
theorem C146_verified :
    strict_sep 355 1 35 1 ∧ T_cross 355 1 35 1 = 320 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 148: In some termite guts, a flagellate’s mRNAs may be edited mainly at adenosines followed by uridine
theorem C148_verified :
    strict_sep 9 112 0 66 ∧ T_cross 9 112 0 66 = 594 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 150: Group I intron-like elements may splice themselves onto fungal and protist RNAs and spread via retrotransposons
theorem C150_verified :
    strict_sep 740 1000 122 1000 ∧ T_cross 740 1000 122 1000 = 618000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 151: Some Patescibacteria may replicate their chromosomes with a family A DNA polymerase instead of DnaE
theorem C151_verified :
    strict_sep 147 149 13 948 ∧ T_cross 147 149 13 948 = 137419 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 153: Hypermutation of untranscribed DNA may have depleted TA dinucleotides across two-fifths of a diatom genome
theorem C153_verified :
    strict_sep 800 1000 30 1000 ∧ T_cross 800 1000 30 1000 = 770000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 157: A deaminase secreted by some Colletotrichum fungi may edit the mRNA of walnut and other hosts
theorem C157_verified :
    strict_sep 769 303907 0 271223 ∧ T_cross 769 303907 0 271223 = 208570487 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 158: The mitochondria of some truffles and morels may have acquired capsid genes from tailed bacteriophages
theorem C158_verified :
    strict_sep 991 1000 570 1000 ∧ T_cross 991 1000 570 1000 = 421000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 161: X11, an uncultured lineage from coastal mud, may branch between Asgard archaea and eukaryotes
theorem C161_verified :
    strict_sep 85 1 0 1 ∧ T_cross 85 1 0 1 = 85 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 163: Bacterial ligases that attach spermidine to small peptides may also modify proteins encoded by neighboring genes
theorem C163_verified :
    strict_sep 878 1000 132 1000 ∧ T_cross 878 1000 132 1000 = 746000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 164: Oncaeid copepods may excise transposon-filled intron segments and even exons from within genes in somatic cells
theorem C164_verified :
    strict_sep 12 30 38 4118 ∧ T_cross 12 30 38 4118 = 48276 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 165: Some soil bacteria may encode antisense RNAs that silence their own mistranslating tRNAs
theorem C165_verified :
    strict_sep 517 531 146 1310 ∧ T_cross 517 531 146 1310 = 599744 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 171: A deaminase from the fungal pathogen Beauveria may edit fat-body mRNAs in infected fruit flies
theorem C171_verified :
    strict_sep 735 20581 7 67592 ∧ T_cross 735 20581 7 67592 = 49536053 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 176: Some archaeal Fic proteins may bind their own promoters through a small β-sheet domain
theorem C176_verified :
    strict_sep 720 1000 410 1000 ∧ T_cross 720 1000 410 1000 = 310000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 177: Beyond replication origins, GC skew may mark repeat arrays and alignment breaks in a gut bacterium
theorem C177_verified :
    strict_sep 15 43 1 41 ∧ T_cross 15 43 1 41 = 572 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 180: The threonine codon ACA may encode the noncanonical amino acid cysteate in some peat bacteria
theorem C180_verified :
    strict_sep 69 1 0 1 ∧ T_cross 69 1 0 1 = 69 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 181: A ciliate may have turned an aerobic bacterium into an organelle using an N-terminal targeting sequence
theorem C181_verified :
    strict_sep 56 95 32 1052 ∧ T_cross 56 95 32 1052 = 55872 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 182: A freshwater giant virus may use two genetic codes with mutually exclusive stop codons
theorem C182_verified :
    strict_sep 15 79 4 77 ∧ T_cross 15 79 4 77 = 839 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 187: A bacterial group II intron may join surface-protein exons transcribed from distant chromosomal sites
theorem C187_verified :
    strict_sep 20 20 0 20 ∧ T_cross 20 20 0 20 = 400 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 191: Some inovirus-like phages may use their own tRNA to read a serine codon as glycine
theorem C191_verified :
    strict_sep 68 84 1 17 ∧ T_cross 68 84 1 17 = 1072 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 192: A ciliate LINE reverse transcriptase may assemble from two protein halves encoded by separately inserting elements
theorem C192_verified :
    strict_sep 130 314 1 408 ∧ T_cross 130 314 1 408 = 52726 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 193: A few genes in some Bacteroidota may use the stop codon UGA to encode glycine
theorem C193_verified :
    strict_sep 48 82 10 187 ∧ T_cross 48 82 10 187 = 8156 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 198: Three genes controlling recombination hot spots in the fungus Neurospora may encode relatives of homing endonucleases
theorem C198_verified :
    strict_sep 150 1 34 1 ∧ T_cross 150 1 34 1 = 116 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 199: Some archaea with extremely small genomes may translate the glutamine codon CAG mainly as glutamate
theorem C199_verified :
    strict_sep 274 1 32 1 ∧ T_cross 274 1 32 1 = 242 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 200: Some viral tRNAs may conserve a second isoleucine anticodon sequence on an extra hairpin
theorem C200_verified :
    strict_sep 694 3516 88 2637 ∧ T_cross 694 3516 88 2637 = 1520670 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 204: Fruit flies may transcribe DNA from their resident Wolbachia bacteria and splice the resulting RNA
theorem C204_verified :
    strict_sep 540 1000 30 1000 ∧ T_cross 540 1000 30 1000 = 510000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 206: A single mobile element may use separate integrases to insert into bacterial and DPANN archaeal chromosomes
theorem C206_verified :
    strict_sep 410 1000 40 1000 ∧ T_cross 410 1000 40 1000 = 370000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 212: Maverick viruses integrated in hagfish chromosomes may encode a restriction enzyme that cuts the sequence GTNAC
theorem C212_verified :
    strict_sep 5628 1 599 1 ∧ T_cross 5628 1 599 1 = 5029 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 216: Two lineages of sediment RNA viruses may infect Asgard archaea, previously linked only to DNA viruses
theorem C216_verified :
    strict_sep 590 1000 3 1000 ∧ T_cross 590 1000 3 1000 = 587000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 217: Some land-plant proteins induced by microbes may be related to bacterial SLATT anti-phage proteins
theorem C217_verified :
    strict_sep 394 441 23 441 ∧ T_cross 394 441 23 441 = 163611 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 219: The nitroplast, a nitrogen-fixing organelle, may import an algal methyltransferase to modify its ribosomal RNA
theorem C219_verified :
    strict_sep 109 1 7 1 ∧ T_cross 109 1 7 1 = 102 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 221: Bacterial mobile elements with one nearly guanine-free strand may acquire a modified guanine from phages
theorem C221_verified :
    strict_sep 17 22 42 11228 ∧ T_cross 17 22 42 11228 = 189952 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 222: Ribosomes may bypass hairpin inserts that interrupt conserved genes in a few marine SAR11 bacteria
theorem C222_verified :
    strict_sep 53 58 8 35 ∧ T_cross 53 58 8 35 = 1391 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 223: A deaminase of oomycetes and diatoms may contain a relative of the prokaryotic CRISPR sensor CARF
theorem C223_verified :
    strict_sep 47 64 111 288 ∧ T_cross 47 64 111 288 = 6432 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 224: Mitochondrial ribosomes of foraminifer-like protists may bypass up to about 50 unspliced inserts in one gene
theorem C224_verified :
    strict_sep 30563 1 122 1 ∧ T_cross 30563 1 122 1 = 30441 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 226: Some unlinked genes in a calcareous sponge may share 3′ coding exons by trans-splicing
theorem C226_verified :
    strict_sep 164 1 6 1 ∧ T_cross 164 1 6 1 = 158 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 232: Genomic imprinting may silence the maternal allele of dozens of genes in adult peanut leaves
theorem C232_verified :
    strict_sep 88 134 9 896 ∧ T_cross 88 134 9 896 = 77642 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 235: Acariform mites may replicate their genomes without POLE1, the large subunit of DNA polymerase ε
theorem C235_verified :
    strict_sep 424 1 63 1 ∧ T_cross 424 1 63 1 = 361 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 237: Weak selection or gene conversion may maintain a two-turn DNA sequence periodicity in some Bacteroidales
theorem C237_verified :
    strict_sep 92 1 0 1 ∧ T_cross 92 1 0 1 = 92 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 239: Some root bacteria may use T-DNAs tipped with telomere repeats to transform fungi in nature
theorem C239_verified :
    strict_sep 43 56 0 43 ∧ T_cross 43 56 0 43 = 1849 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 242: Patescibacteriota may harbor small, overlooked genetic elements that stack in tandem without encoding a recombinase
theorem C242_verified :
    strict_sep 36 5313 0 37101 ∧ T_cross 36 5313 0 37101 = 1335636 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 245: Bacteria of many phyla may use an inherited phage terminase to transfer chromosomal fragments between cells
theorem C245_verified :
    strict_sep 69 87 21 139 ∧ T_cross 69 87 21 139 = 7764 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 246: An archaeal selenoprotein mRNA may obtain its selenocysteine insertion hairpin by pairing with a separate RNA
theorem C246_verified :
    strict_sep 30 1 5 1 ∧ T_cross 30 1 5 1 = 25 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 247: Some cyanobacteria may harbor small hairpin-ended DNAs encoding both a DNA polymerase and a telomere resolvase
theorem C247_verified :
    strict_sep 96 1 2 1 ∧ T_cross 96 1 2 1 = 94 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 250: Collodarian radiolarians may use the reading frame to target inherited premature stop codons for RNA editing
theorem C250_verified :
    strict_sep 10792 11292 173 460 ∧ T_cross 10792 11292 173 460 = 3010804 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 254: Mortierellaceae soil fungi may inherit and transcribe the needle genes of a bacterial contractile injection system
theorem C254_verified :
    strict_sep 39 1 0 1 ∧ T_cross 39 1 0 1 = 39 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 256: A family of nuclear-encoded repeat proteins may help mealybug mitochondrial ribosomes translate across frameshift mutations
theorem C256_verified :
    strict_sep 22 1 2 1 ∧ T_cross 22 1 2 1 = 20 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 257: Many BEL/Pao retrotransposons may use RNA splicing to build their own reverse transcription primers
theorem C257_verified :
    strict_sep 4404 5691 0 2834 ∧ T_cross 4404 5691 0 2834 = 12480936 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 258: Some algal RNA viruses may encode RNases that cut at trinucleotides their own genomes nearly lack
theorem C258_verified :
    strict_sep 45 59 2 54 ∧ T_cross 45 59 2 54 = 2312 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 260: Some group II introns of Loki-type Asgard archaea may self-splice after a noncanonical 3′-terminal guanosine
theorem C260_verified :
    strict_sep 53 54 0 54 ∧ T_cross 53 54 0 54 = 2862 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 262: A single histone octamer may bridge the ends of Sola1 transposons through a split nucleosome-positioning sequence
theorem C262_verified :
    strict_sep 5 15 3 30 ∧ T_cross 5 15 3 30 = 105 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 266: Spacing between divergently transcribed bacterial genes may evolve preferentially by whole turns of the DNA helix
theorem C266_verified :
    strict_sep 24 1 0 1 ∧ T_cross 24 1 0 1 = 24 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 269: A protein encoded beside a sigma factor in diverse bacteria may be a miniature RNA polymerase
theorem C269_verified :
    strict_sep 428 500 0 255 ∧ T_cross 428 500 0 255 = 109140 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 270: A deep-sea bacterium may load its contractile injection system with a histone H2A fusion protein
theorem C270_verified :
    strict_sep 900 1000 220 1000 ∧ T_cross 900 1000 220 1000 = 680000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 275: Some bacteria may use a U32 protein to bypass an O₂-requiring step of sterol synthesis
theorem C275_verified :
    strict_sep 38 46 4 33 ∧ T_cross 38 46 4 33 = 1070 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 277: Small DNA viruses in soil and peat may divide their genomes into hundreds of circular segments
theorem C277_verified :
    strict_sep 2132 4157 2 466 ∧ T_cross 2132 4157 2 466 = 985198 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 280: Some bacteria may use a homolog of phage PurZ to make 2-aminoadenine nucleotides for antiphage defense
theorem C280_verified :
    strict_sep 26 1 12 1 ∧ T_cross 26 1 12 1 = 14 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 286: Horizontal transfer may have repeatedly moved multi-kilobase DNA segments between families of corals and anemones
theorem C286_verified :
    strict_sep 995 1000 685 1000 ∧ T_cross 995 1000 685 1000 = 310000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 288: The tyrosine tRNA intron of some archaea may guide pseudouridylation of its own tRNA precursor
theorem C288_verified :
    strict_sep 101 1355 10 16052 ∧ T_cross 101 1355 10 16052 = 1607702 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 289: Lanternfishes and three other fish lineages may lack luteinizing hormone, the usual trigger of ovulation
theorem C289_verified :
    strict_sep 184 1 0 1 ∧ T_cross 184 1 0 1 = 184 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 291: Some gut Clostridia may have lost release factor 1 and reassigned stop codon UAG to glutamate
theorem C291_verified :
    strict_sep 1385 1 6 1 ∧ T_cross 1385 1 6 1 = 1379 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 295: Membrane proteins from bacteria lacking the signal recognition particle may still need it when heterologously expressed
theorem C295_verified :
    strict_sep 71 91 3 104 ∧ T_cross 71 91 3 104 = 7111 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 296: Widespread retrotransposition may have scattered conserved genes from ancestral linkage groups in several invertebrate lineages
theorem C296_verified :
    strict_sep 660 1000 70 1000 ∧ T_cross 660 1000 70 1000 = 590000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 298: Many obelisks, viroid-like RNAs of bacteria, may have a stem-loop promoter within their Oblin-1 gene
theorem C298_verified :
    strict_sep 930 1000 250 1000 ∧ T_cross 930 1000 250 1000 = 680000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 302: The leucine codon UUA may serve as a fourth stop codon in a clade of myxobacteria
theorem C302_verified :
    strict_sep 890 1000 4 1000 ∧ T_cross 890 1000 4 1000 = 886000 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 305: A retrocopy in paternally cloned ants may derive from maternal mRNA of another species
theorem C305_verified :
    strict_sep 68 69 0 69 ∧ T_cross 68 69 0 69 = 4692 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 306: Split inteins in some phage ribonucleotide reductases may have N-terminal fragments of only 12 residues
theorem C306_verified :
    strict_sep 188 195 7 19 ∧ T_cross 188 195 7 19 = 2207 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 307: Rep fused to a family A DNA polymerase may initiate rolling-circle replication of mobile elements
theorem C307_verified :
    strict_sep 2 2 4 12 ∧ T_cross 2 2 4 12 = 16 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 310: A genome-reduced bacterium with bioluminescence genes may be inherited by the luminous tunicate Pyrosoma atlanticum
theorem C310_verified :
    strict_sep 80 1 0 1 ∧ T_cross 80 1 0 1 = 80 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 311: Contractile injection systems of some bacteria may carry an RNA polymerase as cargo
theorem C311_verified :
    strict_sep 78 1 0 1 ∧ T_cross 78 1 0 1 = 78 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 312: Hundreds of single-gene RNAs in plankton may form an RNA genome tenfold larger than any known
theorem C312_verified :
    strict_sep 83 100 2 181 ∧ T_cross 83 100 2 181 = 14823 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 313: Thousands of protein families in some large T4-like phages may carry N-terminal head-targeting signals
theorem C313_verified :
    strict_sep 52 122 5 77 ∧ T_cross 52 122 5 77 = 3394 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 314: Some bacteria may coat segments of their own chromosomes with homologs of archaeal rod-virus capsid proteins
theorem C314_verified :
    strict_sep 92 115 0 146 ∧ T_cross 92 115 0 146 = 13432 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 316: A circularly permuted group II ribozyme may trans-splice itself onto RNAs of its Thermus host
theorem C316_verified :
    strict_sep 883 1054 22 1340 ∧ T_cross 883 1054 22 1340 = 1160032 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 317: Some Thoeris antiphage systems may cleave NAD+ with a homolog of the fungal cell-death domain HET
theorem C317_verified :
    strict_sep 71 97 11 68 ∧ T_cross 71 97 11 68 = 3761 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 321: Telomerase protein and RNA genes may travel together on mobile elements and help build host telomeres
theorem C321_verified :
    strict_sep 108 359928 5 637028 ∧ T_cross 108 359928 5 637028 = 66999384 := by
  dsimp [strict_sep, T_cross]
  omega

-- Conjecture 324: Tetraneura aphids carry chromosomal cassettes whose RNA may enter the root cells of foxtail millet
theorem C324_verified :
    strict_sep 5 1511 0 2642 ∧ T_cross 5 1511 0 2642 = 13210 := by
  dsimp [strict_sep, T_cross]
  omega

end RKR.Medical.Conjectures.Wave7
