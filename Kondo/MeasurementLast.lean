module

public import Kondo.MeasurementSelect
public import Kondo.SoundExponent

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

open Reduction.SectorField

set_option exponentiation.threshold 1024

def last (g u : ℝ) (c : Bool) (m : ℕ) := sSup {x : ℝ | 0 < x ∧
    standard m ≤ tail g u x 0.0199 c m}

theorem achieved (hB : Large m g) (hg : 0 < g) (hl : g ≤ 1/2^73)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) (c : Bool) :
    last g u c m ∈ Set.Ioo (g^2/160) (360*g^2) ∧
      Measurement.crossing g u c m (last g u c m) := by
  obtain ⟨t,ht,hx⟩ := selected hB hg hl hu hu' c
  have hm : IsGreatest {x : ℝ | 0 < x ∧ standard m ≤ tail g u x 0.0199 c m} t := by
    refine ⟨⟨lt_trans (by positivity) ht.1,hx.1.ge⟩,?_⟩
    intro x h
    exact le_of_not_gt fun e => (hx.2 x e).not_ge h.2
  rw [last,hm.csSup_eq]
  exact ⟨ht,hx⟩

theorem joint {G U : ℕ → ℝ} (d : Regime G U) (hg : Tendsto G atTop (𝓝 0)) (c : ℕ → Bool) :
    let t := fun m => last (G m) (U m) (c m) m
    (∀ᶠ m in atTop, t m ∈ Set.Ioo ((G m)^2/160) (360*(G m)^2) ∧
        Measurement.crossing (G m) (U m) (c m) m (t m)) ∧
      Tendsto t atTop (𝓝 0) ∧
      Tendsto (fun m => Real.log (t m)/Real.log (G m)) atTop (𝓝 2) := by
  intro t
  have he : ∀ᶠ m in atTop, t m ∈ Set.Ioo ((G m)^2/160) (360*(G m)^2) ∧
      Measurement.crossing (G m) (U m) (c m) m (t m) := by
    filter_upwards [d.large,hg.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/2^73))]
      with m hm hl
    obtain ⟨hp,_,hu,hu',hB⟩ := hm
    exact achieved hB hp hl.le hu hu' (c m)
  refine ⟨he,d.exponent hg ?_⟩
  filter_upwards [he] with m hm
  exact ⟨hm.1.1.le,hm.1.2.le.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))⟩

end Measurement

end Kondo
