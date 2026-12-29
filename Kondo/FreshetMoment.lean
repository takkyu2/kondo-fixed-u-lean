module

public import Kondo.FreshetCost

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

open MeasureTheory

variable {V : Type} [Fintype V] {J : V → V → ℝ}
  {E : Levels (oneBody J)} {x y i j : V}
  {a b c s t g u v T d : ℝ} {p f h : ℝ → ℝ} {U W Z Y : V → ℝ → ℝ}
  {z : Lab V}


variable {e r q : ℝ} {F G : ℝ → ℝ → ℝ}

variable {σ : ℝ → ℝ} {S : V → ℝ}

theorem power_shrink (ha : 0 ≤ a) (hab : a ≤ b) (hu : ∀ i, Continuous (U i)) :
    power a (fun _ => 1) U ≤ power b (fun _ => 1) U := by
  simp only [power,strip,one_mul]
  refine sum_le_sum fun i _ => intervalIntegral.integral_mono_interval le_rfl ha hab ?_
    (((hu i).pow 2).intervalIntegrable _ _)
  exact ae_of_all _ fun _ => sq_nonneg _

theorem InverseRow.thermal (h : InverseRow E) (ht : 0 < T) (x : V)
    (hs : ∀ e, σ e ^ 2 = e ^ 2) :
    power (mid T) (fun _ => 1) (packet E x (fun e => flight T (σ e))) ≤ 1 := by
  refine (power_shrink (mid_pos ht).le (half_le_self (by positivity : 0 ≤ 1/T))
    (packet_cont E x (F := fun e => flight T (σ e)) (fun _ => flight_cont _ _))).trans ?_
  refine (h.pass x (1/T) (continuous_const (y := (1:ℝ)))
    (F := fun e => flight T (σ e)) (fun _ => flight_cont _ _)
    (q := 1/4) (r := 1/4) (by norm_num) ?_).trans (by norm_num)
  intro e he
  have hn : σ e ≠ 0 := by
    intro hh;have h' := hs e;rw [hh,zero_pow (by decide)] at h'
    exact he (sq_eq_zero_iff.mp h'.symm)
  simpa only [hs] using flight_zero ht hn

end Chrono

end Reduction

end Kondo
