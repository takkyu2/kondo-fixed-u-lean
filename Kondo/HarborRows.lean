module

public import Kondo.HarborMass

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Harbor

open Bragg Kondo.Cubic Kondo.DOS Surge Lieb

variable {g u T ε δ D : ℝ} {m : ℕ} {s : Finset (Cube m)} {c : Bool}

theorem grand_bound (s : Finset (Cube m))
    (hx : ∀ j, |(∑ i ∈ s, column (state m g u T) j i) - s.card*Bragg.mass (state m g u T)| ≤
      δ*s.card) :
    state m g u T (M (profile s)*M (profile s)) ≤ 2*(δ*s.card)*s.card := by
  rw [moment]
  apply (le_abs_self _).trans
  apply size
  intro j
  rw [contrast,column_mean]
  exact hx j

theorem arithmetic {n b v k : ℝ} (hn : 0 ≤ n) (he : 0 < ε) (hd : 0 < D)
    (hk : 0 ≤ k) (hk' : k ≤ D) (hf : 1/(ε^2/D) ≤ n)
    (hv : v ≤ 2*(ε^2/D*n)*n) (hb : b^2 ≤ k*(v+2*n)*(1/4)) : b ≤ ε*n := by
  have h := (div_le_iff₀' (by positivity : 0 < ε^2/D)).mp hf
  have hh : v+2*n ≤ 4*(ε^2/D*n)*n := by
    linarith only [hv,mul_le_mul_of_nonneg_right h hn]
  apply le_of_sq_le_sq _ (by positivity)
  refine hb.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hk)
    (by norm_num : (0:ℝ) ≤ 1/4)).trans ?_)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk'
    (by positivity : 0 ≤ 4*(ε^2/D*n)*n)) (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq ?_
  field_simp

theorem rows (hg : 0 < g) (hu : 0 < u) (hc : 3*g/4+u/2 ≤ 1) (ht : 0 < T)
    {θ : ℕ → ℝ} (hp : ∀ m, 0 < θ m) (hθ : Tendsto θ atTop (𝓝 T)) (c : ℕ → Bool) :
    Rows (fun m => bulk m g u (θ m) (c m)) := by
  obtain ⟨R,hR⟩ := hθ.bddAbove_range
  obtain ⟨K,hK⟩ := ((continuous_factor hu ht).tendsto.comp hθ).bddAbove_range
  have hu₁ (m : ℕ) : θ m ≤ R := hR ⟨m,rfl⟩
  have hu₂ (m : ℕ) : factor u (θ m) ≤ K := hK ⟨m,rfl⟩
  have hn (m : ℕ) : 0 < factor u (θ m) := lt_of_lt_of_le zero_lt_one (majorant hu (hp m)).1
  have hk : 0 < K := (hn 0).trans_le (hu₂ 0)
  intro ε he
  obtain ⟨N,hN⟩ := column_free hg hu.le hc ((hp 0).trans_le (hu₁ 0))
    (by positivity : 0 < ε^2/K)
  obtain ⟨L,hL⟩ := exists_nat_gt (1/(ε^2/K))
  refine ⟨max N L,fun m s hs j => ?_⟩
  obtain ⟨ha,hb⟩ := max_le_iff.mp hs
  exact arithmetic (by positivity) he hk (hn m).le (hu₂ m)
    (hL.le.trans (by exact_mod_cast hb))
    (grand_bound s (hN m _ (hp m) (hu₁ m) s ha)) (cost hg hu hc (hp m) (c m) s j)

end Harbor

end Kondo
