module

public import Kondo.BraggSpectrum

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bragg

open Kondo.Cubic Kondo.DOS

variable {m : ℕ} {s : Finset (Cube m)} {d a g u T : ℝ}

def cost (s : Finset (Cube m)) :=
  ∑ k, (Cubic.Q k)⁻¹ * (shape s k)^2

theorem cost_bound (s : Finset (Cube m)) (hd : 0 < d) :
    cost s ≤ d^2*s.card + 96*(s.card:ℝ)^2/d := by
  let L := ((4*m+6:ℕ):ℝ)
  let N := (Fintype.card (Cube m):ℝ)
  let c := cut (L/d)
  have hl : 0 < L := by unfold L; positivity
  have hn : N = L^3 := volume_eq m
  have hx (k : Cube m) : (Cubic.Q k)⁻¹ * (shape s k)^2 ≤
      d^2*(shape s k)^2 + (L^2 * (4*(s.card:ℝ)^2/N)) * c (radius k) := by
    apply (mul_le_mul_of_nonneg_right (split_cost hd k) (sq_nonneg _)).trans
    rw [add_mul,mul_right_comm (L^2) (4*(s.card:ℝ)^2/N)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (shape_cap s k)
      (mul_nonneg (sq_nonneg _) (cut_nn _ _)))
  have he := (radial_bound m c (cut_nn _)).trans
    (mul_le_mul_of_nonneg_left (radial_cut (div_nonneg hl.le hd.le) _).2 (by norm_num))
  refine (sum_le_sum (s:=univ) (fun k _ => hx k)).trans ?_
  rw [sum_add_distrib,← Finset.mul_sum,shape_parseval,← Finset.mul_sum]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left he ?_).trans_eq ?_)
  · rw [hn]
    positivity
  rw [hn]
  field_simp
  ring

theorem cost_small (hd : 0 < d) (hs : d^3 ≤ (s.card:ℝ)) :
    cost s ≤ 97*(s.card:ℝ)^2/d := by
  refine (cost_bound s hd).trans ?_
  rw [← le_sub_iff_add_le,← sub_div,le_div_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) s.card)]

end Bragg

end Kondo
