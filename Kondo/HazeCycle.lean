module

public import Kondo.HazeClock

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

variable {I V : Type} [Fintype I] [Fintype V] {A B Z : Matrix I I ℝ}
  {a b c d e dt s t T : ℝ} {m n : ℕ} {E : Levels (oneBody (cubeJ m))}

def span (v : Slot V n → ℝ) := ∑ k : Fin n, size (fun i => v (k,i))

theorem span_cs (v : Slot V n → ℝ) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    span v ^ 2 ≤ (∑ i, (w i)⁻¹ ^ 2) * ∑ j : Slot V n, (w j.1 * v j)^2 := by
  have he := sum_mul_sq_le_sq_mul_sq univ (fun i => (w i)⁻¹)
    (fun i => w i * size (fun j => v (i,j)))
  simp only [← mul_assoc,inv_mul_cancel₀ (hw _).ne',one_mul,mul_pow,size_sq,
    Finset.mul_sum] at he
  rw [Fintype.sum_prod_type]
  simpa only [mul_pow,← mul_assoc,Finset.mul_sum] using! he

theorem blur_span (q : Detailed E n dt T) (hs : 0 < s) (hl : s ≤ 1) (i : MeshBox m n) :
    span (blur m n dt s i) ≤ 2048 * amp s := by
  have hd := q.step
  apply le_of_sq_le_sq _ (by unfold amp;positivity)
  refine (span_cs _ _ (leash_pos hd hs i.1)).trans
    ((mul_le_mul (leash_sum hd q.small hs hl i.1) (weighted_blur q hs i)
      (by positivity) (by positivity)).trans ?_)
  rw [amp,mul_pow,mul_pow,Real.sq_sqrt hs.le]
  field_simp
  norm_num

end Chrono

end Reduction

end Kondo
