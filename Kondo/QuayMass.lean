module

public import Kondo.QuayPair

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace SectorField

variable {V : Type} [Fintype V] {A B : Op V} {c : Bool} {T : ℝ}

open Thermo OrderingField

def weight (L : Levels A) (c : Bool) (T : ℝ) (i : Config V) :=
  Real.exp (-L.e i/T) / partitionQ A T c

theorem weight_pos (L : Levels A) (hp : 0 < partitionQ A T c) (i : Config V) :
    0 < weight L c T i := div_pos (Real.exp_pos _) hp

theorem log_weight (L : Levels A) (ht : 0 < T) (hp : 0 < partitionQ A T c) (i : Config V) :
    T*Real.log (weight L c T i) = energyQ A T c - L.e i := by
  rw [weight,Real.log_div (Real.exp_pos _).ne' hp.ne',Real.log_exp,energyQ]
  field_simp
  ring

theorem normalization (L : Levels A) (K : Levels B) (hp : 0 < partitionQ A T c) :
    (∑ i, ∑ j, overlap L K c i j * weight L c T i) = 1 := by
  simp only [← Finset.sum_mul,row,weight,← mul_div_assoc,← Finset.sum_div]
  convert div_self hp.ne' using 2
  rw [L.part_eq]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem normalization' (L : Levels A) (K : Levels B) (hp : 0 < partitionQ B T c) :
    (∑ i, ∑ j, overlap L K c i j * weight K c T j) = 1 := by
  rw [sum_comm]
  simp only [overlap_swap L K]
  exact normalization K L hp

end SectorField

end Reduction

end Kondo
