module

public import Kondo.FreshetTotal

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

theorem InverseRow.occupied_zero (h : InverseRow E) (b : ℝ) (x : V)
    (hs : ∀ e, σ e ^ 2 = e ^ 2) :
    power b (fun _ => 1) (packet E x (fun e => occupied (σ e))) ≤ 1 := by
  refine (h.pass x b (continuous_const (y := (1:ℝ)))
    (F := fun e => occupied (σ e)) (fun _ => occupied_cont _)
    (q := 1/4) (r := 1/4) (by norm_num) ?_).trans (by norm_num)
  intro e _
  simpa only [hs] using Chrono.occupied_zero (σ e) b

theorem InverseRow.occupied_one (h : InverseRow E) (hb : 0 ≤ b) (x : V)
    (hs : ∀ e, σ e ^ 2 = e ^ 2) :
    power b (fun t => t) (packet E x (fun e => occupied (σ e))) ≤ 2 := by
  refine (h.pass x b continuous_id'
    (F := fun e => occupied (σ e)) (fun _ => occupied_cont _)
    (q := 0) (r := 1) zero_le_one ?_).trans (by norm_num)
  intro e _
  simpa only [hs] using Chrono.occupied_one (σ e) hb

end Chrono

end Reduction

end Kondo
