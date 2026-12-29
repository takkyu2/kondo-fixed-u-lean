module

public import Kondo.LadderRange

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {I M D : Type} {d : I → I → ℝ} {f g : I → ℝ} {w v : List M → ℝ}
  {a b c h p q r s t u : ℝ} {m : List M} {i j : I}
  {C U : I → I → ℝ} {V P Q : I → Poly I M} {dt : ℝ}
  {A B H : Matrix I I ℝ} {W Z R : I → Wire I M}
variable {ψ : M → M → ℝ} {l : ℝ}
variable [Fintype I]
variable {F : ℝ → Matrix I I ℝ} {δ : ℝ}

structure Screens (F : ℝ → Matrix I I ℝ) : Prop where
  norm : ∀ {l}, 0 < l → ‖F l‖ ≤ 1
  comm : ∀ {s l}, 0 < s → 0 < l → F s * F l = F l * F s
  step : ∀ {l}, 0 < l →
    F l = (1/16:ℝ) • F (4*l) + (15/16:ℝ) • (F (4*l) * F l)

theorem Screens.balance (he : A = (1/16:ℝ) • B + (15/16:ℝ) • (B*A))
    (R : Matrix I I ℝ) :
    ‖R*A‖ ≤ ‖R*B‖/16 + 15/16*‖R*B*A‖ := by
  conv_lhs => rw [he,mul_add,mul_smul_comm,mul_smul_comm,← mul_assoc]
  refine (norm_add_le _ _).trans ?_
  rw [Mesh.scale_norm,Mesh.scale_norm,abs_of_pos (by norm_num : (0:ℝ) < 1/16),
    abs_of_pos (by norm_num : (0:ℝ) < 15/16)]
  exact le_of_eq (by ring)

theorem Screens.compare (p : Screens F) (R : Matrix I I ℝ) (hl : 0 < l) :
    ‖R*F l‖ ≤ ‖R*F (4*l)‖/16 + ‖R*F (4*l)*F (4*l)‖ := by
  have h := balance (p.step hl) (R*F (4*l))
  have he := Mesh.product_norm (le_refl ‖R*F (4*l)*F (4*l)‖) (p.norm hl)
  linarith only [h,he,balance (p.step hl) R,norm_nonneg (R*F (4*l)*F (4*l))]

theorem Screens.extend (p : Screens F) (hd : 0 < δ)
    (ha : ‖A‖ ≤ (5/4)*δ*s)
    (h : ∀ l, 0 < l → l ≤ s → ‖A*F l*F l‖ ≤ δ*l)
    (hl : 0 < l) : ‖A*F l‖ ≤ 2^3*δ*l := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (s/l) (show (1:ℝ) < 4 by norm_num)
  have aux (n : ℕ) (l : ℝ) (hl : 0 < l) (hn : s < 4^n*l) :
      ‖A*F l‖ ≤ 2^3*δ*l := by
    induction n generalizing l with
    | zero =>
      rw [pow_zero,one_mul] at hn
      exact (Mesh.product_norm ha (p.norm hl)).trans
        (by linarith only [mul_lt_mul_of_pos_left hn hd,mul_pos hd hl])
    | succ n ih =>
      by_cases ht : 4*l ≤ s
      · have hu := ih (4*l) (by positivity) (by rw [← mul_assoc,← pow_succ];exact hn)
        exact (p.compare _ hl).trans (by
          linarith only [hu,h _ (by positivity) ht,mul_pos hd hl])
      exact (Mesh.product_norm ha (p.norm hl)).trans (by
        linarith only [mul_lt_mul_of_pos_left (not_le.mp ht) hd,mul_pos hd hl])
  exact aux n _ hl ((div_lt_iff₀ hl).mp hn)

end Reduction

end Kondo
