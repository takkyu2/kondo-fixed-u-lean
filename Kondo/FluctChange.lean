module

public import Kondo.FluctLink

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Fluct

open OrderingField Thermo Reduction.SectorField Tiling

variable {V : Type} [Fintype V] {A B D : Op V} {c : Bool} {T : ℝ}

theorem source (L : Levels A) (K : Levels B) (c : Bool) (hd : Dᵀ = D) (T : ℝ) :
    (∑ i, ∑ j, link L K c D i j * Reduction.SectorField.weight L c T i) = gibbs A T c (D*D) := by
  rw [L.gibbs_eq,Finset.sum_div]
  simp only [← Finset.sum_mul,rows L K c hd,Reduction.SectorField.weight]
  exact sum_congr rfl fun _ _ => by ring

theorem target (L : Levels A) (K : Levels B) (c : Bool) (hd : Dᵀ = D)
    (hq : totalQ V * D = D * totalQ V) (T : ℝ) :
    (∑ i, ∑ j, link L K c D i j * Reduction.SectorField.weight K c T j) = gibbs B T c (D*D) := by
  rw [sum_comm]
  simp only [swap L K c hd hq]
  exact source K L c hd T

theorem change (L : Levels A) (K : Levels B) (c : Bool) (hd : Dᵀ = D)
    (ha : totalQ V * A = A * totalQ V) (T : ℝ) :
    (∑ i, ∑ j, link L K c D i j * Reduction.SectorField.weight L c T i * (K.e j - L.e i)) =
      gibbs A T c (D*B*D-D*D*A) := by
  rw [L.gibbs_eq,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  have he : L.rep (selectQ V c*(D*D*A)*selectQ V c) i i =
      L.rep (selectQ V c*(D*D)*selectQ V c) i i * L.e i := by
    rw [← Matrix.mul_assoc (selectQ V c),Matrix.mul_assoc _ A,← select_comm ha c,
      ← Matrix.mul_assoc _ _ A,L.rep_mul,L.rep_self,mul_diagonal]
  rw [mul_sub,sub_mul,map_sub,Matrix.sub_apply,he]
  simp_rw [mul_right_comm (link L K c D i _) (Reduction.SectorField.weight L c T i)]
  rw [← Finset.sum_mul]
  simp only [mul_sub,Finset.sum_sub_distrib,moment L K c hd,← Finset.sum_mul,rows L K c hd,Reduction.SectorField.weight]
  ring

end Fluct

end Kondo
