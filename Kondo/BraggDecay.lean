module

public import Kondo.BraggGlobal

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bragg

open Kondo.Cubic Kondo.DOS

variable {m : ℕ} {s : Finset (Cube m)} {d a g u T : ℝ}

variable {ω : ∀ m, Op (Cube m) →ₗ[ℝ] ℝ} {φ : ℕ → ℕ}
  {W : Site → Site → ℝ} {b : ℝ}

theorem Local.summable (hp : StrictMono φ) (hl : Local ω φ W)
    (hh : ∀ᶠ n in atTop, ∀ i, (∑ j, |zz (ω (φ n)) i j|) ≤ 1024) (i : Site) :
    Summable (fun j => |W i j|) ∧ ∑' j, |W i j| ≤ 1024 := by
  have h (s : Finset Site) : ∑ j ∈ s, |W i j| ≤ 1024 := by
    apply le_of_tendsto (tendsto_finsetSum s fun j _ => (hl i j).abs)
    filter_upwards [hp.tendsto_atTop.eventually (eventually_injective cube_separates s),
      hh] with n hn hh'
    apply le_trans _ (hh' (cubeMod (φ n) i))
    exact sum_le_sum_of_injOn (cubeMod (φ n)) hn (subset_univ _) (fun _ _ => le_rfl)
      (fun _ _ _ => abs_nonneg _)
  have hs := summable_of_sum_le (fun _ => abs_nonneg _) h
  exact ⟨hs,hs.tsum_le_of_sum_le h⟩

theorem Order.zero (h : Order W b) (hs : Summable (fun j => |W 0 j|)) : b = 0 := by
  have ha (j : Site) : |cubeSign j| = 1 := by rw [← cubeSign_mod 0 j,color_abs]
  have hz := (h 0).abs
  simp only [abs_mul,ha,one_mul] at hz
  exact abs_eq_zero.mp (tendsto_nhds_unique hz hs.tendsto_cofinite_zero)

end Bragg

end Kondo
