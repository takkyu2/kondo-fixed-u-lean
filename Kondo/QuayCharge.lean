module

public import Kondo.QuayMass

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

theorem selected_diagonal (L : Levels A) (hq : totalQ V * A = A * totalQ V)
    (c : Bool) (i : Config V) :
    L.rep (selectQ V c*A*selectQ V c) i i = L.rep (selectQ V c) i i * L.e i := by
  rw [select_comm hq c,Matrix.mul_assoc,select_sq,L.rep_mul,L.rep_self,diagonal_mul,mul_comm]

theorem change (L : Levels A) (K : Levels B) (hq : totalQ V * A = A * totalQ V)
    (c : Bool) (T : ℝ) :
    (∑ i, ∑ j, overlap L K c i j * weight L c T i * (K.e j - L.e i)) =
      gibbs A T c (B-A) := by
  rw [L.gibbs_eq,Finset.sum_div]
  apply sum_congr rfl
  intro i _
  rw [mul_sub,sub_mul,map_sub,Matrix.sub_apply,selected_diagonal L hq]
  simp_rw [mul_right_comm (overlap L K c i _) (weight L c T i)]
  rw [← Finset.sum_mul]
  simp only [mul_sub,Finset.sum_sub_distrib,mean,← Finset.sum_mul,row,weight]
  ring

end SectorField

end Reduction

end Kondo
