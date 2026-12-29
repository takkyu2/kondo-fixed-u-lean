module

public import Kondo.QuayCharge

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

theorem trial (L : Levels A) (K : Levels B) (ht : 0 < T)
    (ha : 0 < partitionQ A T c) (hb : 0 < partitionQ B T c) (i j : Config V) :
    T*(overlap L K c i j * weight L c T i - overlap L K c i j * weight K c T j) +
      overlap L K c i j * weight L c T i * (energyQ B T c - energyQ A T c) ≤
      overlap L K c i j * weight L c T i * (K.e j - L.e i) := by
  have hp : 0 ≤ overlap L K c i j := sq_nonneg _
  have he := mul_le_mul_of_nonneg_left
    (scalar_dual (weight_pos L ha i) (weight_pos K hb j)) (mul_nonneg ht.le hp)
  have hl : T*(Real.log (weight L c T i) - Real.log (weight K c T j)) =
      energyQ A T c - L.e i - (energyQ B T c - K.e j) := by
    rw [mul_sub,log_weight L ht ha,log_weight K ht hb]
  linarith only [he,congrArg (fun x => overlap L K c i j * weight L c T i * x) hl]

/-- Gibbs' variational inequality with the very same projection in both traces.
Only the reference Hamiltonian needs to commute with charge. -/
theorem tangentQ (ha : Aᵀ = A) (hb : Bᵀ = B) (ht : 0 < T)
    (hq : totalQ V * A = A * totalQ V)
    (hA : 0 < partitionQ A T c) (hB : 0 < partitionQ B T c) :
    energyQ B T c ≤ energyQ A T c + gibbs A T c (B-A) := by
  obtain ⟨L⟩ := Levels.exists_of_symm ha
  obtain ⟨K⟩ := Levels.exists_of_symm hb
  have he := sum_le_sum (s:=univ) fun i _ =>
    sum_le_sum (s:=univ) fun j _ => trial L K ht hA hB i j
  rw [change L K hq] at he
  have hf := normalization L K hA
  simp only [← Finset.sum_mul] at hf
  simp only [sum_add_distrib,← Finset.mul_sum,sum_sub_distrib,
    ← Finset.sum_mul,hf,normalization' L K hB] at he
  linarith only [he]

end SectorField

end Reduction

end Kondo
