module

public import Kondo.BraggRecover

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bragg

open Kondo.Cubic Kondo.DOS

variable {m : ℕ} {s : Finset (Cube m)} {d a g u T : ℝ}

variable {X Y : Cube m → ℝ} {ε : ℝ}

/-- A uniform local replacement costs twice the pointwise error when
we subtract the spatial mean. -/
theorem contrast_error (s : Finset (Cube m)) (he : ∀ i, |X i-Y i| ≤ ε) :
    |contrast s X - contrast s Y| ≤ 2*ε*s.card := by
  have hb (v : Finset (Cube m)) : |(∑ i ∈ v, X i) - ∑ i ∈ v, Y i| ≤ v.card*ε := by
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ v).trans ((sum_le_sum (fun i _ => he i)).trans_eq
      (by rw [sum_const,nsmul_eq_mul]))
  have hm : |τ X - τ Y| ≤ ε := by
    rw [τ,τ,← sub_div,abs_div,abs_of_pos (volume m),div_le_iff₀ (volume m),mul_comm ε]
    simpa only [card_univ] using hb univ
  have hs := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) s.card)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) s.card),← abs_mul] at hs
  simp only [Nat.abs_cast] at hs
  unfold contrast
  rw [sub_sub_sub_comm,← mul_sub]
  exact (abs_sub _ _).trans ((add_le_add (hb s) hs).trans_eq (by ring))

theorem recovered_sum (s : Finset (Cube m)) (g u a : ℝ) (X Y : Cube m → ℝ) :
    contrast s (fun i => recover g u a (X i) (Y i)) =
      recover g u a (contrast s X) (contrast s Y) := by
  simp only [← test,recover,Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

theorem color_scale (s : Finset (Cube m)) (x : ℝ) (hs : x*x=1) (X : Cube m → ℝ) :
    |contrast s (fun i => X i*x)| = |contrast s X| := by
  have hx : |x| = 1 := by nlinarith only [sq_abs x,sq x,hs,abs_nonneg x]
  rw [← test,← test]
  simp only [← mul_assoc,← Finset.sum_mul,abs_mul,hx,mul_one]

end Bragg

end Kondo
