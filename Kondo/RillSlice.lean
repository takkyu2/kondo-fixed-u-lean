module

public import Kondo.LagActual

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

open MeasureTheory Kondo.Gas

variable {f : ℝ → ℝ} {G : (k : ℕ) → Fin k → ℝ}
  {a b c ε δ T t dt : ℝ} {n : ℕ} {k : Fin n}

def tileInt (f : ℝ → ℝ) (dt : ℝ) (i : ℕ) :=
  ∫ t in (i:ℝ)*dt..((i+1:ℕ):ℝ)*dt, f t

theorem tile_sum (hf : Continuous f) (he : (n:ℝ)*dt = b) :
    (∑ k : Fin n, tileInt f dt k.val) = ∫ t in (0:ℝ)..b, f t := by
  rw [Fin.sum_univ_eq_sum_range (tileInt f dt)]
  have h := intervalIntegral.sum_integral_adjacent_intervals (μ:=MeasureTheory.volume) (f:=f)
    (a := fun i : ℕ => (i:ℝ)*dt) (n:=n) (fun _ _ => hf.intervalIntegrable _ _)
  simpa only [Nat.cast_zero,zero_mul,he] using! h

theorem tile_cost (hf : Continuous f) (hd : 0 < dt) (i : ℕ)
    (h : ∀ x ∈ Set.Icc ((i:ℝ)*dt) ((i:ℝ)*dt+dt), |a - f x| ≤ c) :
    |dt * a - tileInt f dt i| ≤ dt*c := by
  have he : ∀ x ∈ Set.uIoc ((i:ℝ)*dt) ((i:ℝ)*dt+dt), ‖a - f x‖ ≤ c := by
    rw [Set.uIoc_of_le (by linarith)]
    intro x hx
    rw [Real.norm_eq_abs]
    exact h x ⟨hx.1.le,hx.2⟩
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const he
  rw [Real.norm_eq_abs,intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _),intervalIntegral.integral_const,add_sub_cancel_left,
    smul_eq_mul,abs_of_pos hd] at hh
  unfold tileInt
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,mul_comm dt c]
  exact hh

end Chrono

end Reduction

end Kondo
