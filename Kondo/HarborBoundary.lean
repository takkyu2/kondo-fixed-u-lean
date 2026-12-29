module

public import Kondo.HarborRows

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Harbor

open Bragg Kondo.Cubic Kondo.DOS Surge Lieb

variable {g u T ε δ D : ℝ} {m : ℕ} {s : Finset (Cube m)} {c : Bool}

variable {θ : ℕ → ℝ} {φ : ℕ → ℕ} {W : Site → Site → ℝ} {e : ℕ → Bool}
  {ω : ∀ m, Probe (Cube m)} {b : ℝ}

theorem summable (hp : StrictMono φ) (hl : Local ω φ W)
    {k : ℕ → ℝ} (hk : Tendsto k atTop (𝓝 D))
    (hh : ∀ᶠ n in atTop, ∀ i, (∑ j, |zz (ω (φ n)) i j|) ≤ k n) (i : Site) :
    Summable (fun j => |W i j|) ∧ ∑' j, |W i j| ≤ D := by
  have h (s : Finset Site) : ∑ j ∈ s, |W i j| ≤ D := by
    apply le_of_tendsto_of_tendsto (tendsto_finsetSum s fun j _ => (hl i j).abs) hk
    filter_upwards [hp.tendsto_atTop.eventually (eventually_injective cube_separates s),
      hh] with n hn hh'
    apply le_trans _ (hh' (cubeMod (φ n) i))
    exact sum_le_sum_of_injOn (cubeMod (φ n)) hn (subset_univ _) (fun _ _ => le_rfl)
      (fun _ _ _ => abs_nonneg _)
  have hs := summable_of_sum_le (fun _ => abs_nonneg _) h
  exact ⟨hs,hs.tsum_le_of_sum_le h⟩

theorem ceiling (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T)
    (hθ : Tendsto θ atTop (𝓝 T)) (hp : StrictMono φ)
    (hb : Tendsto (fun n => Bragg.mass (bulk (φ n) g u (θ (φ n)) (e (φ n)))) atTop (𝓝 b)) :
    b ≤ cubeMagnetization g u T ^ 2 := by
  by_contra! he
  obtain ⟨a,ha,hb'⟩ := exists_between he
  apply hb'.not_ge
  apply le_of_tendsto hb
  filter_upwards [hp.tendsto_atTop.eventually (Fluct.upper hg hu ht hθ ha)] with n hn
  exact (hn (e _)).le

set_option exponentiation.threshold 1024

theorem floor (hg : 0 < g) (hu : 0 < u) (ht : 0 < T)
    (hθ : Tendsto θ atTop (𝓝 T)) (hp : StrictMono φ) (hv : ∀ m, 0 < θ m)
    (hb : Tendsto (fun n => Bragg.mass (bulk (φ n) g u (θ (φ n)) (e (φ n)))) atTop (𝓝 b))
    (hl : g ≤ 1/2^72) (hu' : u ≤ 1/2^253) (hc : ∀ᶠ n in atTop, θ (φ n) ≤ g^2/160) :
    0.0004 ≤ factor u T * b := by
  have h : 3*g/4+u/2 ≤ 1 := by linarith only [hl,hu']
  apply ge_of_tendsto ((((continuous_factor hu ht).tendsto.comp hθ).comp hp.tendsto_atTop).mul hb)
  filter_upwards [hp.tendsto_atTop.eventually (cube_fixed_u_window u hu.le hu' g ⟨hg,hl⟩).1,
    hc] with n hn ht'
  refine (hn _ (hv _) ht').trans ?_
  simp only [Bragg.mass,Function.comp_apply,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (magnetic hg.le hu h (hv _) _ false (e _)) (sq_nonneg _)

end Harbor

end Kondo
