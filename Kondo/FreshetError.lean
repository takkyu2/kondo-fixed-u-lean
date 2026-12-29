module

public import Kondo.FreshetNeg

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

theorem InverseRow.missing (h : InverseRow E) (ht : 0 < T) (x : V)
    (hs : ∀ e, σ e ^ 2 = e ^ 2) :
    power (mid T) (fun _ => 1) (packet E x (fun e => Chrono.missing T (σ e))) ≤ 4*T := by
  refine (h.pass x (mid T) (continuous_const (y := (1:ℝ)))
    (F := fun e => Chrono.missing T (σ e)) (fun _ => missing_cont _ _)
    (q := 0) (r := 2*T) (by positivity) ?_).trans (by linarith)
  intro e he
  have hn : σ e ≠ 0 := by
    intro hh;have h' := hs e;rw [hh,zero_pow (by decide)] at h'
    exact he (sq_eq_zero_iff.mp h'.symm)
  simpa only [hs] using missing_sq ht hn

end Chrono

end Reduction

end Kondo
