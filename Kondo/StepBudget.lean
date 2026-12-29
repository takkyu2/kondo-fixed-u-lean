module

public import Kondo.OmitPoint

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

open Kondo.Gas Kondo.Gas.Hub Kondo.Reduction.Tied Event

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {A B S Y : Op V} {T g u dt : ℝ} {n : ℕ} {k : Fin n}
  {R : Fin n → Option (Gas.Field V)} {D : Fin n → Op V} {M : Set (Fin n)}
  {E : Levels (oneBody J)} {L : List (Fin n)} {b : Gas.Config (Slot V n) Mark}

variable {l : Pick V n} {ω : Op V →ₗ[ℝ] ℝ}

variable {a p d : ℝ} {C : Gas.Field (Slot V n) → Gas.Field (Slot V n) → ℝ}
  {W : List (Gas.Field (Slot V n))} {f : Obs (Slot V n)}

variable (z : Lab V)

theorem budget_zero : budget (0:Op V) = 0 := by simp [budget,size]

theorem budget_cont : Continuous (budget : Op V → ℝ) := by
  change Continuous (fun A : Op V => budget A)
  simp only [budget,size]
  fun_prop

def slopePay (F : ℝ → Op V) (t : ℝ) := budget (t⁻¹ • (F t - F 0))

variable {F : ℝ → Op V}

theorem slope_rate (h : HasDerivAt F A 0) :
    Tendsto (fun n => slopePay F (z.dt n)) atTop (𝓝 (budget A)) := by
  have he : Tendsto (fun n => (z.dt n)⁻¹ • (F (z.dt n) - F 0)) atTop (𝓝 A) := by
    simpa [Function.comp_def,Lab.dt] using!
      (hasDerivAt_iff_tendsto_slope_zero.mp h).comp (step_limit z.temp)
  exact budget_cont.continuousAt.tendsto.comp he

theorem slope_cap (F : ℝ → Op V) (hd : 0 < dt) :
    Cap (F dt - F 0) (dt*slopePay F dt) := by
  have hh := (cap_budget (dt⁻¹ • (F dt - F 0))).scale dt
  rw [smul_inv_smul₀ hd.ne',abs_of_pos hd] at hh
  exact hh

end Chrono

end Reduction

end Kondo
