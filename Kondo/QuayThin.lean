module

public import Kondo.QuayField

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace SectorField

open Tiling OrderingField

variable {m : ℕ} {g u T h s : ℝ} {c : Bool}

variable {b : ℕ → ℝ}

theorem root_unbounded :
    Tendsto (fun m : ℕ => Real.sqrt ((4*m+6:ℕ):ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (f:=fun x : ℕ => x) (fun x => show x ≤ 4*x+6 by omega) tendsto_id))

def lifted (b : ℕ → ℝ) (m : ℕ) := b m + 1/Real.sqrt ((4*m+6:ℕ):ℝ)

theorem lifted_large (hp : ∀ᶠ m in atTop, 0 ≤ b m) :
    Tendsto (fun m => ((4*m+6:ℕ):ℝ)*lifted b m) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ root_unbounded
  filter_upwards [hp] with m hm
  rw [lifted,mul_add,← mul_div_assoc,mul_one,Real.div_sqrt]
  exact le_add_of_nonneg_left (by positivity)

theorem lifted_small (hb : Tendsto b atTop (𝓝 (0:ℝ))) (hp : ∀ᶠ m in atTop, 0 ≤ b m) :
    Tendsto (lifted b) atTop (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hx := hb.add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop root_unbounded)
    rw [add_zero] at hx
    exact hx
  filter_upwards [hp] with m hm
  exact add_pos_of_nonneg_of_pos hm (by positivity)

theorem bracket (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T)
    (c : ℕ → Bool) (hp : ∀ᶠ m in atTop, 0 ≤ b m) :
    ∀ᶠ m in atTop, 0 ≤ response g u T (b m) (c m) m ∧
      response g u T (b m) (c m) m ≤ response g u T (lifted b m) (c m) m := by
  filter_upwards [hp] with m hm
  have hr := increasing hg hu ht (c m) m
  exact ⟨(response_zero g u T (c m) m).ge.trans (hr hm),
    hr (le_add_of_nonneg_right (by positivity))⟩

end SectorField

end Reduction

end Kondo
