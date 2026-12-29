module

public import Kondo.EstuaryDecay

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

open DOS
variable {η : V → ℝ}

theorem pair_zero (e : ℝ) : pairArea e e = 0 := by
  simp [pairArea,exchangeWeight,show ¬ (0 < e ∧ e < 0) from
    fun h => (not_lt.mpr h.1.le) h.2]

theorem area_repeat (he : e ≠ 0) :
    Tendsto (fun d => poleArea d e e) (𝓝[>] (0:ℝ)) (𝓝 (pairArea e e)) := by
  have hc : ContinuousAt (fun d => -(d/(e^2+d^2))) (0:ℝ) := by
    refine ContinuousAt.neg (ContinuousAt.div continuousAt_id ?_ ?_)
    · fun_prop
    simp [he]
  rw [pair_zero]
  have hh : Tendsto (fun d => -(d/(e^2+d^2))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [ContinuousWithinAt,zero_div,neg_zero] using hc.continuousWithinAt (s := Set.Ioi (0:ℝ))
  exact hh.congr' (by
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact (area_diag hd e).symm)

theorem area_limit (he : e ≠ 0) (hr : r ≠ 0) :
    Tendsto (fun d => poleArea d e r) (𝓝[>] (0:ℝ)) (𝓝 (pairArea e r)) := by
  by_cases hh : e = r
  · subst r;exact area_repeat he
  exact area_off he hr hh

end Chrono

end Reduction

end Kondo
