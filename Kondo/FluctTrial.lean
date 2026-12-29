module

public import Kondo.FluctChange

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Fluct

open OrderingField Thermo Reduction.SectorField Tiling

variable {V : Type} [Fintype V] {A B D : Op V} {c : Bool} {T : ℝ}

theorem scalar (L : Levels A) (K : Levels B) (ht : 0 < T)
    (ha : 0 < partitionQ A T c) (hb : 0 < partitionQ B T c) (D : Op V) (i j : Config V) :
    T*(link L K c D i j * Reduction.SectorField.weight L c T i - link L K c D i j * Reduction.SectorField.weight K c T j) +
      link L K c D i j * Reduction.SectorField.weight L c T i * (energyQ B T c - energyQ A T c) ≤
      link L K c D i j * Reduction.SectorField.weight L c T i * (K.e j - L.e i) := by
  have hp : 0 ≤ link L K c D i j := sq_nonneg _
  have he := mul_le_mul_of_nonneg_left
    (scalar_dual (weight_pos L ha i) (weight_pos K hb j)) (mul_nonneg ht.le hp)
  have hl : T*(Real.log (Reduction.SectorField.weight L c T i) - Real.log (Reduction.SectorField.weight K c T j)) =
      energyQ A T c - L.e i - (energyQ B T c - K.e j) := by
    rw [mul_sub,log_weight L ht ha,log_weight K ht hb]
  linarith only [he,congrArg (fun x => link L K c D i j * Reduction.SectorField.weight L c T i * x) hl]

/-- A signed perturbation of the canonical or grand-canonical Gibbs state.
No inverse or logarithm of the perturbing operator occurs. -/
theorem signed (ha : Aᵀ = A) (hb : Bᵀ = B) (ht : 0 < T)
    (hq : totalQ V * A = A * totalQ V)
    (hA : 0 < partitionQ A T c) (hB : 0 < partitionQ B T c)
    (hd : Dᵀ = D) (hD : totalQ V * D = D * totalQ V) :
    T*(gibbs A T c (D*D) - gibbs B T c (D*D)) +
      gibbs A T c (D*D) * (energyQ B T c - energyQ A T c) ≤
      gibbs A T c (D*B*D) - gibbs A T c (D*D*A) := by
  obtain ⟨L⟩ := Levels.exists_of_symm ha
  obtain ⟨K⟩ := Levels.exists_of_symm hb
  have he := sum_le_sum (s:=univ) fun i _ =>
    sum_le_sum (s:=univ) fun j _ => scalar L K ht hA hB D i j
  rw [change L K c hd hq,map_sub] at he
  have hf := source L K c hd T
  simp only [← Finset.sum_mul] at hf
  simpa only [sum_add_distrib,← Finset.mul_sum,sum_sub_distrib,
    ← Finset.sum_mul,hf,target L K c hd hD T] using he

end Fluct

end Kondo
