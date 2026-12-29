module

public import Kondo.FreshetMatch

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

def exchangeWeight (e r : ℝ) := if 0 < e ∧ r < 0 then (e-r)⁻¹ else 0

theorem occupied_total (e r : ℝ) :
    Tendsto (fun b => ∫ t in (0:ℝ)..b, occupied e t * occupied (-r) t)
      atTop (𝓝 (exchangeWeight e r)) := by
  by_cases he : 0 < e
  · by_cases hr : r < 0
    · have hh (t : ℝ) : occupied e t * occupied (-r) t = Real.exp (-t*(e-r)) := by
        rw [occupied,occupied,ite_eq_left he,ite_eq_left (neg_pos.mpr hr),← Real.exp_add]
        congr 1;ring
      simp only [hh,exchangeWeight,ite_eq_left (And.intro he hr)]
      exact exp_total (by linarith)
    simp [occupied,exchangeWeight,hr]
  simp [occupied,exchangeWeight,he]

end Chrono

end Reduction

end Kondo
