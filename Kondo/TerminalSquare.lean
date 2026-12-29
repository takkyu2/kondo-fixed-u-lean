module

public import Kondo.TerminalInverse

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {I : Type} [Fintype I] [DecidableEq I]
  {F : ℝ → Matrix I I ℝ} {C W H A B : Matrix I I ℝ}
  {x y : I → ℝ} {a c s t b l M δ : ℝ}


omit [DecidableEq I] in
theorem Screens.square_to_single (p : Screens F) (ha : 0 ≤ a) (hs : 0 < s)
    (h : ‖y‖ ≤ a*s^2)
    (hq : ∀ t, 0 < t → ‖(F t * F t) *ᵥ y‖ ≤ a*t^2) :
    WindowBound F s (8*a*s) y := by
  refine ⟨h.trans (by linarith only [mul_nonneg ha (sq_nonneg s)]),?_⟩
  intro t ht
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (s/t) (show (1:ℝ) < 4 by norm_num)
  have aux (n : ℕ) (t : ℝ) (ht : 0 < t) (hl : s < 4^n*t) :
      ‖F t *ᵥ y‖ ≤ 8*a*s*t := by
    induction n generalizing t with
    | zero =>
      rw [pow_zero,one_mul] at hl
      exact (mv_le (p.norm ht) h).trans (by
        linarith only [mul_le_mul_of_nonneg_left hl.le (mul_nonneg ha hs.le),
          mul_nonneg ha (sq_nonneg s)])
    | succ n ih =>
      have hu : 0 < 4*t := by positivity
      by_cases hh : 4*t ≤ s
      · have hi := ih (4*t) hu (by rw [← mul_assoc,← pow_succ];exact hl)
        have hd : ‖(F (4*t)*F t) *ᵥ y‖ ≤ a*(4*t)^2 := by
          conv_lhs => rw [p.comm hu ht,p.step ht,add_mul,smul_mul_assoc,smul_mul_assoc,
            p.comm hu ht,mul_assoc,add_mulVec,smul_mulVec,smul_mulVec]
          refine (norm_add_le ..).trans ?_
          rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
          norm_num
          have hx := mv_le (p.norm ht) (hq _ hu)
          rw [mulVec_mulVec] at hx
          linarith only [hq _ hu,hx,mul_nonneg ha (sq_nonneg (4*t))]
        rw [p.step ht,add_mulVec,smul_mulVec,smul_mulVec]
        refine (norm_add_le ..).trans ?_
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
        norm_num
        linarith only [hi,hd,mul_le_mul_of_nonneg_left hh (mul_nonneg ha ht.le),
          mul_nonneg ha (sq_nonneg t)]
      exact (mv_le (p.norm ht) h).trans (by
        linarith only [mul_le_mul_of_nonneg_left (not_le.mp hh).le (mul_nonneg ha hs.le),
          mul_nonneg ha (sq_nonneg s)])
  exact aux n t ht ((div_lt_iff₀ ht).mp hn)

end Reduction

end Kondo
