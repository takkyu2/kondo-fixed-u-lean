module

public import Kondo.SurgeTotal

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Surge

open Lieb Pinch

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y P D R : Op V} {g u T a b d t p q : ℝ} {ω : Probe V}

variable {L : Levels A}

theorem link (hp : |p| = 1) (Y X Z : Op V) (hx : Cap X a) (hz : Cap Z b) :
    Cap (comm Y (X*Z)) (extent (bracket p Y X) * b + a * extent (bracket p Y Z)) := by
  have he : p*p=1 := by rw [← sq,← sq_abs,hp,one_pow]
  have hh : comm Y (X*Z) = bracket p Y X * Z + p • (X * bracket p Y Z) := by
    rw [comm,bracket,bracket,Matrix.sub_mul,Matrix.mul_sub,smul_mul_assoc,mul_smul_comm,
      smul_sub,smul_smul,he,one_smul,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
    abel
  rw [hh]
  exact ((costed _).mul hz).add (((hx.mul (costed _)).scale p).mono (by rw [hp,one_mul]))

theorem blur_leg (L : Levels A) (ho : Function.Injective o) (i : V × Bool) :
    Cap (blur L 0 (leg o i)) Lieb.cost :=
  blur_cap L ((unit_leg ho i).mono (by norm_num)) _

theorem dual_leg (L : Levels A) (ho : Function.Injective o) (i : V × Bool) (T : ℝ) :
    Cap (second L T (leg o i)) (toll T * Lieb.cost) := by
  unfold second
  exact ((blur_cap L ((unit_leg ho i).mono (by norm_num)) _).scale _).mono
    (by rw [abs_of_pos (show 0 < toll T from Real.exp_pos _)])

theorem local_comm (L : Levels A) (ho : Function.Injective o) (hp : |p| = 1)
    (h : Fast L o p Y a) (h' : Fast L o p Yᵀ a) (T : ℝ) :
    Cap (comm Y (witness L o T)) (4*margin T*a) := by
  have hw (i : V × Bool) :=
    (link hp Y _ _ (Lieb.transpose (unit_leg ho i)) (blur_leg L ho i)).sub
      (link hp Y _ _ (dual_leg L ho i T) (Lieb.transpose (unit_leg ho i)))
  have hs : comm Y (witness L o T) =
      ∑ i, (comm Y ((leg o i)ᵀ * blur L 0 (leg o i)) -
        comm Y (second L T (leg o i) * (leg o i)ᵀ)) := by
    rw [witness,comm_sumR]
    refine sum_congr rfl fun i _ => ?_
    simp only [point,comm,Matrix.mul_sub,Matrix.sub_mul]
    abel
  rw [hs]
  refine (Cap.sum univ fun i _ => hw i).mono ?_
  simp only [one_mul,mul_one,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  have hl := Lieb.cost_pos.le
  have hu : 0 ≤ toll T := (Real.exp_pos _).le
  have h1 := mul_le_mul_of_nonneg_right (h'.raised_sum hp) hl
  have h2 := h.smooth_sum 0
  have h3 := h.second_sum T
  have h4 := mul_le_mul_of_nonneg_left (h'.raised_sum hp) (mul_nonneg hu hl)
  have h5 := mul_le_mul_of_nonneg_right (margin_bounds T).2.1 h.1
  have h6 := mul_le_mul_of_nonneg_right (margin_bounds T).2.2 h.1
  linarith only [h1,h2,h3,h4,h5,h6]

end Surge

end Kondo
