module

public import Kondo.MeasurementMove
public import Kondo.MeasurementCold

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Measurement

open Thermo Readout OrderingField

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A B X : Op V} {g u T t h s r : ℝ} {c : Bool} {m : ℕ}
variable {a b d v : ℝ} {θ : ℕ → ℝ}

set_option exponentiation.threshold 1024

theorem enough (hg : 0 < g) (hl : g ≤ 1/2^73) (hu : 0 ≤ u) (hu' : u ≤ 1/2^253)
    (hc : 360*g^2 ≤ T) (m : ℕ) :
    (gap g u T (g/32) false m + g*(g/32)^2)/(2*T*(g/32)) ≤ 0.01988 := by
  have ht := lt_of_lt_of_le (by positivity) hc
  obtain ⟨hh,he,hs,v,hv,hg',hv',hl'⟩ := blend hg hl ht
  apply scale hg hl ht hc hv'
  rw [gap,prior,prior]
  by_cases h : T ≤ v/40
  · exact Or.inr (fine_gain hg hl' hu hu' ht (Or.inr h) hh hs hv m)
  exact Or.inl (loose_gain hg (hl.trans (by norm_num)) hu hu' (by linarith) hh he m)

theorem hot (hg : 0 < g) (hl : g ≤ 1/2^73) (hu : 0 ≤ u) (hu' : u ≤ 1/2^253)
    (hc : 360*g^2 ≤ T) (m : ℕ) (c : Bool) :
    let n := (Fintype.card (Cube m):ℝ)
    tail g u T 0.0199 c m ≤ (n+1)*Real.exp (-(g/10^6)*n) := by
  intro n
  have ht := lt_of_lt_of_le (by positivity) hc
  have hh := improbable hg.le hu ht (show 0 < g/32 by positivity)
    (by linarith only [hl]) false m 0.0199 (enough hg hl hu hu' hc m)
  apply (comparison hg.le hu ht m 0.0199 c).2.trans
  refine mul_le_mul_of_nonneg_left (hh.trans (Real.exp_le_exp.mpr ?_)) (by positivity)
  exact mul_le_mul_of_nonneg_right (by linarith only [hg]) (Cubic.volume m).le

end Measurement

end Kondo
