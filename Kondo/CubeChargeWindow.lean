module

public import Kondo.PinchDominance

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

/-- A two-sided, square-root-volume estimate for the grand probability
of half filling. The same constant gives domination of all nonnegative
magnetization weights by the exactly half-filled canonical state. -/
theorem cube_charge_window :
    ∃ C : ℝ → ℝ, ∀ T, 0 < T → 0 < C T ∧ ContinuousAt C T ∧
    ∀ g u : ℝ, 0 ≤ g → 0 < u → 3*g/4+u/2 ≤ 1 → ∀ m : ℕ,
      let A := H (ordering _) (cubeJ m) g u
      let p := partitionQ A T true / partitionQ A T false
      let d := 8*Real.sqrt (1+2*T/u)
      p * Real.sqrt (Fintype.card (Cube m)) ∈ Set.Icc (1/d) (C T) ∧
      ∀ (f : Cube m → ℝ) (w : ℝ → ℝ), (∀ x, 0 ≤ w x) →
        let X := diagonal (fun x : Config (Cube m) => w (M f x x))
        gibbs A T false X ≤ d * C T * gibbs A T true X := by
  refine ⟨Pinch.ceiling,fun T ht => ⟨Pinch.ceiling_pos T,?_,?_⟩⟩
  · unfold Pinch.ceiling Pinch.margin Pinch.toll
    fun_prop (disch := positivity)
  intro g u hg hu hc m A p d
  have hg' := Pinch.cubic m hg hu.le hc
  have hp := Fluct.zero_pos hg hu.le ht true m
  have hq := Fluct.zero_pos hg hu.le ht false m
  refine ⟨⟨(div_le_iff₀ (Pinch.scale_pos hu ht)).mpr ?_,Pinch.upper hg' hp hq⟩,
    fun f w hw => Pinch.profile m hg hu hc ht f hw⟩
  rw [mul_comm]
  exact Pinch.lower hg' (cube_bip m) hu ht hq

end Kondo
