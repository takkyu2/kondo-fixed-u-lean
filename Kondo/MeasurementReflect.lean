module

public import Kondo.MeasurementCompare

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Measurement

open Thermo Readout OrderingField

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A B X : Op V} {g u T t h s r : ℝ} {c : Bool} {m : ℕ}
variable {a b d : ℝ} {θ : ℕ → ℝ}

open Tiling

theorem swap (f : V → ℝ) (w : ℝ → ℝ) :
    reflection V * spin_test f w = spin_test f (fun x => w (-x)) * reflection V := by
  have h := reflection_M f
  rw [diag_M,neg_mul] at h
  ext i j
  have hx := congrArg (fun B : Op V => B i j) h
  simp only [mul_diagonal,Matrix.neg_apply,diagonal_mul] at hx
  rw [spin_test,spin_test,mul_diagonal,diagonal_mul]
  by_cases he : reflection V i j = 0
  · rw [he,mul_zero,zero_mul]
  have hev : value f j = -value f i := mul_left_cancel₀ he
    (by linarith only [hx])
  rw [hev,mul_comm]

theorem symmetric (o : V → ℕ) (J : V → V → ℝ) (g u T : ℝ) (c : Bool)
    (f : V → ℝ) (w : ℝ → ℝ) :
    gibbs (H o J g u) T c (spin_test f w) =
      gibbs (H o J g u) T c (spin_test f (fun x => w (-x))) := by
  have he : spin_test f (fun x => w (- -x)) = spin_test f w := by simp
  rw [← sub_eq_zero,← map_sub]
  apply Fluct.odd
  rw [mul_sub,swap,swap,he,neg_mul,sub_mul,neg_sub]

end Measurement

end Kondo
