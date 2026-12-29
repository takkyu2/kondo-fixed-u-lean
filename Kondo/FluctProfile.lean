module

public import Kondo.FluctVanish
public import Kondo.BraggHigh

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Fluct

open OrderingField Thermo Reduction.SectorField Tiling

variable {V : Type} [Fintype V] {A B D : Op V} {c : Bool} {T : ℝ}

variable {m : ℕ} {g u a h : ℝ}

theorem profile (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (c : Bool)
    {f : Cube m → ℝ} (hf : ∀ i, |f i| ≤ 1) :
    let ω := gibbs (H (ordering _) (cubeJ m) g u) T c
    |ω (M f*M f)/(Fintype.card (Cube m):ℝ)^2| ≤ second g u T c m := by
  intro ω
  rw [abs_div,abs_of_nonneg (sq_nonneg (Fintype.card (Cube m):ℝ)),second]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  rw [Bragg.expand,Bragg.expand]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun j _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have he : 0 ≤ cubeColor i * cubeColor j * zz ω i j :=
    (cube_thermal_sign m g u T hg hu ht).2 c i j
  conv_rhs => rw [← abs_of_nonneg he,abs_mul,abs_mul,Bragg.color_abs,Bragg.color_abs]
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hf i) (hf j) (abs_nonneg _) zero_le_one)
    (abs_nonneg _)

theorem profile_upper (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T)
    {θ : ℕ → ℝ} (hl : Tendsto θ atTop (𝓝 T)) {e : ℝ} (he : cubeMagnetization g u T ^ 2 < e) :
    ∀ᶠ m in atTop, ∀ (c : Bool) (f : Cube m → ℝ), (∀ i, |f i| ≤ 1) →
      |gibbs (H (ordering _) (cubeJ m) g u) (θ m) c (M f*M f) /
        (Fintype.card (Cube m):ℝ)^2| < e := by
  filter_upwards [hl.eventually (lt_mem_nhds ht),upper hg hu ht hl he] with m hm hv
  exact fun c _ hf => (profile hg hu hm c hf).trans_lt (hv c)

theorem profile_vanish (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T)
    {θ : ℕ → ℝ} (hl : Tendsto θ atTop (𝓝 T)) (hz : cubeMagnetization g u T = 0)
    (c : ℕ → Bool) {f : ∀ m, Cube m → ℝ} (hf : ∀ m i, |f m i| ≤ 1) :
    Tendsto (fun m => gibbs (H (ordering _) (cubeJ m) g u) (θ m) (c m) (M (f m)*M (f m)) /
      (Fintype.card (Cube m):ℝ)^2) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (vanish hg hu ht hl hz c)
  filter_upwards [hl.eventually (lt_mem_nhds ht)] with m hm
  rw [Real.norm_eq_abs]
  exact profile hg hu hm (c m) (hf m)

end Fluct

end Kondo
