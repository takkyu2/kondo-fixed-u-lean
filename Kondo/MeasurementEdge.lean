module

public import Kondo.MeasurementLikely
public import Kondo.MeasurementMoving

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Measurement

open Info Thermo Readout OrderingField

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A B X : Op V} {g u T t h s r : ℝ} {c : Bool} {m : ℕ}
variable {a b d : ℝ} {θ : ℕ → ℝ}

theorem suppressed (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T)
    (hl : Tendsto θ atTop (𝓝 T)) (c : ℕ → Bool)
    (ha : cubeMagnetization g u T < a) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ m in atTop, tail g u (θ m) a (c m) m ≤
      Real.exp (-r*(Fintype.card (Cube m):ℝ)) := by
  obtain ⟨b,hb,hba⟩ := exists_between ha
  have hy : Tendsto (fun s : ℝ => rate g u T s + g*s/(2*T)) (𝓝[>] 0)
      (𝓝 (cubeMagnetization g u T)) := by
    have h0 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero,zero_div,add_zero] using
      (rate_zero hg hu ht).add ((h0.const_mul g).div_const (2*T))
  have h0 : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  have h1 : ∀ᶠ s in 𝓝[>] (0:ℝ), s < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨s,hs,h1,he⟩ := (h0.and (h1.and (hy.eventually (gt_mem_nhds hb)))).exists
  have hz := (direction hg hu ht hl c hs).add
    ((tendsto_const_nhds (x := g*s)).div (hl.const_mul 2) (by positivity))
  refine ⟨2*s*(a-b),mul_pos (by positivity) (sub_pos.mpr hba),?_⟩
  filter_upwards [hl.eventually (lt_mem_nhds ht),hz.eventually (gt_mem_nhds he)] with m hm hx
  refine improbable hg hu hm hs h1.le (c m) m a ?_
  rw [add_div,show g*s^2/(2*θ m*s) = g*s/(2*θ m) by field_simp]
  exact hx.le

theorem present (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T)
    (hl : Tendsto θ atTop (𝓝 T)) (c : ℕ → Bool)
    (ha : 0 ≤ a) (hx : a < cubeMagnetization g u T) (hr : 0 < r) :
    ∀ᶠ m in atTop, Real.exp (-r*(Fintype.card (Cube m):ℝ)) ≤ tail g u (θ m) a (c m) m := by
  obtain ⟨b,hab,hb⟩ := exists_between hx
  have h0 : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  have h1 : ∀ᶠ s in 𝓝[>] (0:ℝ), s < min 1 r :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min zero_lt_one hr))
  obtain ⟨s,hs,h1,he⟩ := (h0.and (h1.and
    ((rate_zero hg hu ht).eventually (lt_mem_nhds hb)))).exists
  have hn := Fluct.volume_top.const_mul_atTop (show 0 < 2*s*(b-a) from
    mul_pos (by positivity) (sub_pos.mpr hab))
  filter_upwards [hl.eventually (lt_mem_nhds ht),hn.eventually (eventually_ge_atTop 1),
    (direction hg hu ht hl c hs).eventually (lt_mem_nhds he)] with m hm hv hy
  obtain ⟨h2,h3⟩ := lt_min_iff.mp h1
  refine le_trans (Real.exp_le_exp.mpr ?_) (likely hg hu hm hs h2.le (c m) m ha hy.le hv)
  exact mul_le_mul_of_nonneg_right (neg_le_neg h3.le) (Cubic.volume m).le

end Measurement

end Kondo
