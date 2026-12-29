module

public import Kondo.CreekForce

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

theorem Pass.field (h : Pass dt s F P) (y c v : I → ℝ)
    (hf : ∀ i, y i - c i = dt * ∑ j, F i j * v j)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : ∀ i, |c i| ≤ a) (hv : ∀ i, |v i| ≤ b)
    (i : I) : |y i - ∑ k, P i k * y k| ≤ 677/s*b + (a+a) := by
  let Y := Matrix.of fun i (_ : I) => y i
  let C := Matrix.of fun i (_ : I) => c i
  let V := Matrix.of fun i (_ : I) => v i
  have he : Y-C = dt • (F*V) := by
    ext x _
    simpa only [Y,C,V,Matrix.sub_apply,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.mul_apply] using hf x
  have hh : Cells C a := fun i _ => hc i
  have hs := (h.error he (fun i _ => hv i) hb).add (hh.sub (hh.left h.mask ha))
  rw [mul_sub,show Y-C-(P*Y-P*C)+(C-P*C) = Y-P*Y by abel] at hs
  simpa only [Y,Matrix.sub_apply,Matrix.of_apply,Matrix.mul_apply] using hs i i

end Chrono

end Reduction

end Kondo
