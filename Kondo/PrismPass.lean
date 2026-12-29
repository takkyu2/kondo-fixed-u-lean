module

public import Kondo.PrismHigh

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

variable {I : Type} [Fintype I] {A B C D F G R U P H : Matrix I I ℝ}
  {i j : I} {s t u g q δ T dt a b p r : ℝ} {m n : ℕ}

structure Pass (dt s : ℝ) (F P : Matrix I I ℝ) : Prop where
  mask : schur P ≤ 1
  high : schur (dt • (F-P*F)) ≤ 677/s
  square : Mesh.Rows (dt • (P*F)) (66*dt*s^2)

theorem Gate.pass (h : Gate dt s F R D) (hf : ∀ i j, F j i = -F i j)
    (hd : ∀ i j, D j i = -D i j) (ha : Focus F R D A s) (ht : 0 < dt)
    (hl : Mesh.Rows (dt • D) (66*dt*s^2)) : Pass dt s F (R*A) := by
  have he : R*A*F = R*D*Rᵀ := by rw [mul_assoc,mask_left ha hf hd,mul_assoc]
  refine ⟨(schur_prod h.path ha.mask).trans_eq (by norm_num),?_,?_⟩
  · rw [he];exact h.high
  rw [he]
  exact square_path h.path hl (by positivity)

end Chrono

end Reduction

end Kondo
