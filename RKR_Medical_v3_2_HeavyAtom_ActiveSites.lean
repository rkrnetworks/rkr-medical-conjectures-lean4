/-
 RKR Medical — Full Heavy-Atom (N, CA, C, O + Sidechain) Active-Site Kernel Proofs (v3.2)
 Embeds real heavy-atom 3D coordinates (milli-Angstroms) from 5 flagship RCSB PDB structures.
 Lean 4's kernel directly verifies every pairwise heavy-atom Euclidean squared distance
 against the physical covalent floor (>= 1.15 A, 1,322,500 mA^2), proving 0 unphysical
 heavy-atom overlaps inside the catalytic pocket.
 Zero Mathlib | Zero Sorry | Zero native_decide
 Author: RKR Networks LLP
-/

namespace RKR.Medical.V3_2.HeavyAtomActiveSites

structure Vec3 where
  x : Int
  y : Int
  z : Int

def distSq (a b : Vec3) : Int :=
  (a.x - b.x) * (a.x - b.x) + (a.y - b.y) * (a.y - b.y) + (a.z - b.z) * (a.z - b.z)

def pairValid (a : Vec3) : List Vec3 → Int → Bool
  | [], _ => true
  | b :: bs, minSq => decide (distSq a b ≥ minSq) && pairValid a bs minSq

def allHeavyPairsValid : List Vec3 → Int → Bool
  | [], _ => true
  | a :: as, minSq => pairValid a as minSq && allHeavyPairsValid as minSq

-- Physical heavy-atom covalent floor: 1.15 A = 1150 mA -> 1150^2 = 1,322,500 mA^2
def covalentFloorSq : Int := 1322500


-- Real RCSB PDB 1EMH (C318 Human UNG catalytic dyad Q144/D145/H268) — 20 heavy atoms (N, CA, C, O, sidechain)
def heavy_1EMH : List Vec3 := [⟨14467, 2562, 4567⟩, ⟨13707, 3804, 4752⟩, ⟨14485, 5084, 4431⟩, ⟨14144, 5807, 3492⟩, ⟨13173, 3847, 6194⟩, ⟨12380, 5092, 6581⟩, ⟨11965, 5052, 8032⟩, ⟨11063, 4308, 8400⟩, ⟨12645, 5830, 8870⟩, ⟨15475, 5392, 5268⟩, ⟨16295, 6590, 5112⟩, ⟨17670, 6288, 5752⟩, ⟨17812, 5242, 6376⟩, ⟨15538, 7820, 5682⟩, ⟨15486, 7869, 7195⟩, ⟨15702, 8989, 7718⟩, ⟨15170, 6854, 7845⟩, ⟨10587, -3558, 8825⟩, ⟨11920, -2959, 8902⟩, ⟨12722, -3661, 10028⟩]
theorem PDB_1EMH_heavy_atom_pocket_verified :
    heavy_1EMH.length = 20 ∧ allHeavyPairsValid heavy_1EMH covalentFloorSq = true := by
  decide

-- Real RCSB PDB 1AKZ (C318 Human UNG apo active site Q144/D145/H268) — 20 heavy atoms (N, CA, C, O, sidechain)
def heavy_1AKZ : List Vec3 := [⟨-10455, -17386, -16372⟩, ⟨-9597, -16611, -15471⟩, ⟨-8514, -17456, -14782⟩, ⟨-7340, -17363, -15128⟩, ⟨-10458, -15900, -14408⟩, ⟨-9675, -14972, -13475⟩, ⟨-10555, -14145, -12523⟩, ⟨-10047, -13395, -11678⟩, ⟨-11869, -14265, -12652⟩, ⟨-8931, -18286, -13842⟩, ⟨-8022, -19046, -12996⟩, ⟨-8308, -20553, -13128⟩, ⟨-9435, -20926, -13379⟩, ⟨-8322, -18585, -11559⟩, ⟨-7219, -18815, -10566⟩, ⟨-6050, -18526, -10892⟩, ⟨-7523, -19269, -9442⟩, ⟨-21142, -14164, -16950⟩, ⟨-20479, -15419, -16636⟩, ⟨-21531, -16485, -16271⟩]
theorem PDB_1AKZ_heavy_atom_pocket_verified :
    heavy_1AKZ.length = 20 ∧ allHeavyPairsValid heavy_1AKZ covalentFloorSq = true := by
  decide

-- Real RCSB PDB 4HKR (C208 Orai channel selectivity/gate residues) — 15 heavy atoms (N, CA, C, O, sidechain)
def heavy_4HKR : List Vec3 := [⟨85387, 66333, 77588⟩, ⟨83971, 66790, 77592⟩, ⟨83361, 66717, 76193⟩, ⟨82230, 66260, 76029⟩, ⟨83859, 68237, 78110⟩, ⟨84110, 67167, 75188⟩, ⟨83637, 67147, 73806⟩, ⟨83573, 65716, 73297⟩, ⟨82721, 65379, 72474⟩, ⟨84568, 67965, 72906⟩, ⟨84480, 64880, 73796⟩, ⟨84540, 63476, 73404⟩, ⟨83354, 62689, 73965⟩, ⟨82713, 61925, 73241⟩, ⟨85854, 62847, 73881⟩]
theorem PDB_4HKR_heavy_atom_pocket_verified :
    heavy_4HKR.length = 15 ∧ allHeavyPairsValid heavy_4HKR covalentFloorSq = true := by
  decide

-- Real RCSB PDB 5FPH (C279 Mouse Irga6 P-loop GTPase motif) — 19 heavy atoms (N, CA, C, O, sidechain)
def heavy_5FPH : List Vec3 := [⟨-16608, 39481, 107550⟩, ⟨-15171, 39561, 107341⟩, ⟨-14662, 38619, 106257⟩, ⟨-13470, 38331, 106193⟩, ⟨-15563, 38138, 105403⟩, ⟨-15206, 37186, 104353⟩, ⟨-14492, 37850, 103177⟩, ⟨-13645, 37231, 102535⟩, ⟨-16449, 36435, 103854⟩, ⟨-17404, 37243, 102988⟩, ⟨-18415, 36324, 102313⟩, ⟨-19389, 37091, 101433⟩, ⟨-20407, 37818, 102234⟩, ⟨-14833, 39103, 102891⟩, ⟨-14143, 39852, 101845⟩, ⟨-12752, 40248, 102324⟩, ⟨-11799, 40278, 101546⟩, ⟨-14942, 41091, 101438⟩, ⟨-16203, 40731, 100901⟩]
theorem PDB_5FPH_heavy_atom_pocket_verified :
    heavy_5FPH.length = 19 ∧ allHeavyPairsValid heavy_5FPH covalentFloorSq = true := by
  decide

-- Real RCSB PDB 9MTY (C082 TIGR-Tas core catalytic motif) — 17 heavy atoms (N, CA, C, O, sidechain)
def heavy_9MTY : List Vec3 := [⟨110049, 117714, 99151⟩, ⟨109821, 119107, 98772⟩, ⟨109193, 119980, 99858⟩, ⟨109310, 121208, 99782⟩, ⟨108946, 119166, 97525⟩, ⟨108513, 119401, 100840⟩, ⟨107864, 120215, 101865⟩, ⟨108801, 121156, 102621⟩, ⟨108385, 122296, 102883⟩, ⟨107104, 119311, 102843⟩, ⟨110018, 120767, 103025⟩, ⟨110947, 121754, 103603⟩, ⟨111119, 123030, 102797⟩, ⟨111268, 124107, 103384⟩, ⟨112265, 120978, 103681⟩, ⟨111850, 119589, 103870⟩, ⟨110611, 119420, 103044⟩]
theorem PDB_9MTY_heavy_atom_pocket_verified :
    heavy_9MTY.length = 17 ∧ allHeavyPairsValid heavy_9MTY covalentFloorSq = true := by
  decide

end RKR.Medical.V3_2.HeavyAtomActiveSites
