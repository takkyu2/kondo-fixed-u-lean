module

public import Kondo.BreakTrace

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Impulse

open Kondo.Gas Kondo.DOS

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B : Op V} {T : ℝ} {w : V → ℝ} {g u h a dt : ℝ}
  {m n : ℕ} {E : Levels (oneBody J)}

/-- One slice is reserved for a finite field and the other n slices
share its time step 1/((n+1)T). -/
theorem shifted {P : ℝ → Op V} (hd : HasDerivAt P A 0) (h0 : P 0 = 1) (T : ℝ) :
    Tendsto (fun n : ℕ => P (rowStep T (n+1))^n) atTop (𝓝 (exp ((1/T) • A))) := by
  let v := fun t : ℝ => t/(1+t)*(1/T)
  have hv : HasDerivAt v (1/T) 0 := by
    have he := hasDerivAt_id' (0:ℝ)
    simpa [v] using! (he.div (he.const_add 1) (by norm_num)).mul_const (1/T)
  have hh : HasDerivAt P A (v 0) := by simpa [v] using hd
  have hx := product_limit (hh.scomp (0:ℝ) hv) (by simp [v,h0])
  refine hx.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he : v (1/n) = rowStep T (n+1) := by
    have hp : (0:ℝ) < n := by positivity
    unfold v rowStep
    push_cast
    rw [show 1/(n:ℝ)/(1+1/(n:ℝ)) = 1/(n+1:ℝ) by field_simp]
    ring
  rw [Function.comp_apply,he]

theorem unmarked (o : V → ℕ) (J : V → V → ℝ) (w : V → ℝ) (g u T : ℝ) :
    Tendsto (fun n => Tied.matrixProduct o J w g u 0 (rowStep T (n+1)) n) atTop
      (𝓝 (Tied.scale V u T • heat (H o J g u) T)) := by
  let R := fun t : ℝ => exp ((-t) • kinetic o J) * Tied.piece w g u 0 t
  have hx : HasDerivAt R (-kinetic o J + ∑ i, Tied.tangent w g u 0 i) 0 := by
    simpa [R,smul_neg,neg_smul] using! (hasDerivAt_exp_smul_const (-kinetic o J) (0:ℝ)).mul
      (Tied.piece_deriv w g u 0)
  have ht := shifted hx (by simp [R]) T
  rw [Tied.tangent_sum,zero_smul,sub_zero,smul_sub,smul_smul,sub_eq_add_neg,← neg_smul,
    ← neg_div,Polymer.exp_shift] at ht
  exact ht

end Impulse

end Reduction

end Kondo
