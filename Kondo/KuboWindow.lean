module

public import Kondo.KuboSize

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Kubo

open Reduction.SectorField OrderingField Tiling

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {T g u h : ℝ} {c : Bool} {m : ℕ}

set_option exponentiation.threshold 1024

theorem hot (hg : 0 < g) (hl : g ≤ 1/2^72) (hu : 0 ≤ u) (hu' : u ≤ 1/2^253)
    (hT : 2^59*g^2 ≤ T) (m : ℕ) : T*total g u T false m ≤ 1024*(Fintype.card (Cube m):ℝ) := by
  have ht := lt_of_lt_of_le (by positivity) hT
  have hn := Cubic.volume m
  have hh := Bragg.high hg hl hu (hu'.trans (by norm_num)) hT (0 : Cube m)
  simp only [Bragg.abs_column hg hu ht,Bragg.column_size] at hh
  have hs := ((size hg.le hu ht false m).2.1.trans
    ((le_div_iff₀' hn).mpr hh))
  rw [scaled,div_le_div_iff₀ (by positivity) hn] at hs
  apply le_of_mul_le_mul_right _ hn
  rw [mul_assoc (1024:ℝ),← sq]
  exact hs

theorem fine (hg : 0 < g) (hl : g ≤ 1/2^250) (hu : 0 ≤ u) (hu' : u ≤ 1/2^253)
    (ht : 0 < T) (m : ℕ) (f : Cube m → ℝ) :
    let ω := gibbs (H (ordering _) (cubeJ m) g u) T false
    ω (M f*M f) - T*deriv (curve g u T false f) 0 ∈
      Set.Icc (0:ℝ) (0.094*g^2*(∑ i, f i^2)/(6*T)) := by
  have he := (spin_rate cube_symm ht (Fluct.zero_pos hg.le hu ht false m) f).1
  have hs := (cube_fixed_u_mixed m _ (ordering_injective _) g u T hg hl hu hu' ht).2.1 f
  exact ⟨he.1,he.2.trans (div_le_div_of_nonneg_right hs (by positivity))⟩

theorem limits (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T)
    {θ : ℕ → ℝ} (hθ : Tendsto θ atTop (𝓝 T)) (c : ℕ → Bool) :
    let a := fun m => scaled g u (θ m) (c m) m
    let b := fun m => Fluct.second g u (θ m) (c m) m
    Tendsto (fun m => b m - a m) atTop (𝓝 0) ∧
      liminf a atTop = liminf b atTop ∧ limsup a atTop = limsup b atTop := by
  intro a b
  have h := (hθ.eventually (lt_mem_nhds ht)).mono (fun m hm => size hg hu hm (c m) m)
  have hr := ((tendsto_const_nhds (x:=g)).div (hθ.const_mul 24)
    (by positivity)).div_atTop Fluct.volume_top
  have he : Tendsto (fun m => b m - a m) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
      (h.mono (fun _ k => sub_nonneg.mpr k.2.1)) (h.mono (fun _ k => k.2.2.2))
  exact ⟨he,same (h.mono (fun _ k => ⟨k.1,k.2.1,k.2.2.1⟩)) he⟩

end Kubo

end Kondo
