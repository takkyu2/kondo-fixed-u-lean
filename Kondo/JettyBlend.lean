module

public import Kondo.PrismLow

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Chrono

open Kondo.Gas

variable {I : Type} [Fintype I] {A B C D F R P : Matrix I I ℝ}
  {x y z w i j : I} {a b t s g u q δ dt : ℝ}
  {G H : List I → ℝ} {U : List (I → ℝ)} {m n : ℕ}

theorem tax_unit (h : ∀ v ∈ U, tax v ≤ 1) : (U.map tax).prod ≤ 1 := by
  induction U with
  | nil => simp
  | cons v U ih =>
    rw [List.map_cons,List.prod_cons]
    rw [List.forall_mem_cons] at h
    exact (mul_le_mul_of_nonneg_left (ih h.2) (tax_nn _)).trans
      ((mul_one _).le.trans h.1)

theorem spread_unit (ha : 0 ≤ a) (h : ∀ W : List I, W.length = U.length → |G W| ≤ a)
    (hv : ∀ v ∈ U, tax v ≤ 1) :
    |spread G U| ≤ a :=
  (spread_crude h).trans (mul_le_of_le_one_right ha (tax_unit hv))

theorem row_unit_tax (hp : schur P ≤ 1) (i : I) : tax (P i) ≤ 1 :=
  (Mesh.schur_row _ _).trans hp

def blend (p : I → ℝ) (G : List I → ℝ) (W : List I) := ∑ k, p k * G (k::W)

theorem spread_blend (G : List I → ℝ) (p : I → ℝ) (U : List (I → ℝ)) :
    spread (blend p G) U = spread G (p::U) := by
  let L : (I → ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun v => ∑ k, p k * v k
    map_add' := by intros;simp [mul_add,sum_add_distrib]
    map_smul' := by
      intro c v
      simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
      exact sum_congr rfl fun k _ => mul_left_comm _ _ _
  }
  exact spread_line L U (fun w k => G (k::w))

end Chrono

end Reduction

end Kondo
