module

public import Kondo.PrismMove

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

variable {E : Levels (oneBody (cubeJ m))} {W : GridV m n} {L : GridR m n}
  {y : Lab (Cube m)}

theorem gate_march (z : Detailed E n dt T) (p : March E dt T q δ g u s W L) :
    Gate dt s (Matrix.of (start E n dt T)) (Matrix.of L) (Matrix.of (stage E n dt T s)) :=
  p.steps (fun v _ R => gated E dt T v R)
    (fun _ _ _ => gate_first z (descend_pos zero_lt_one) (by unfold descend;norm_num))
    (fun _ _ _ _ _ f _ ih => gate_step z f.1.1.scale f.1.1.unit ih)

theorem mask_link (h : Focus F R D A s) :
    F*Aᵀ = R*D := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  exact (sum_congr rfl fun _ _ => mul_comm _ _).trans (h.cross _ _)

theorem mask_left (h : Focus F R D A s) (hf : ∀ i j, F j i = -F i j)
    (hd : ∀ i j, D j i = -D i j) :
    A*F = D*Rᵀ := by
  have he := congrArg Matrix.transpose (mask_link h)
  have hf' : Fᵀ = -F := Matrix.ext hf
  have hd' : Dᵀ = -D := Matrix.ext hd
  rw [transpose_mul,transpose_mul,transpose_transpose,hf',hd',mul_neg,neg_mul,neg_inj] at he
  exact he

end Chrono

end Reduction

end Kondo
