module

public import Kondo.SoundRate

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

set_option exponentiation.threshold 650

variable {G U Θ b : ℕ → ℝ}

theorem Large.log_bound (d : Large m g) (hg : 0 < g) :
    let N := (Fintype.card (Cube m):ℝ)
    (1+Real.log (N+1))/(N*g) ≤ 1/((4*m+6:ℕ):ℝ) := by
  let L := ((4*m+6:ℕ):ℝ)
  have hl : 10^6 ≤ L := d.length
  have hp : 0 < L := by unfold L; positivity
  have hx : 100 ≤ L*g := d.coupling hg
  have he := log_price m
  dsimp only
  rw [Cubic.volume_eq] at he ⊢
  field_simp
  linarith only [he,hl,mul_le_mul_of_nonneg_left hx hp.le]

def Regime (G U : ℕ → ℝ) :=
  ∀ᶠ m in atTop, 0 < G m ∧ G m ≤ 1/2^72 ∧ 0 ≤ U m ∧ U m ≤ 1/2^253 ∧
    2*10^21 ≤ (m:ℝ)*G m

theorem Regime.large (d : Regime G U) :
    ∀ᶠ m in atTop, 0 < G m ∧ G m ≤ 1/2^72 ∧ 0 ≤ U m ∧ U m ≤ 1/2^253 ∧ Large m (G m) := by
  unfold Regime at d
  filter_upwards [d,eventually_ge_atTop (10^64)] with m hm hn
  obtain ⟨hg,hl,hu,hu',hx⟩ := hm
  exact ⟨hg,hl,hu,hu',hn,hx⟩

theorem Regime.log_limit (d : Regime G U) :
    Tendsto (fun m => let n := (Fintype.card (Cube m):ℝ); (1+Real.log (n+1))/(n*G m))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (vanishes 1) ?_
    (d.large.mono fun _ h => h.2.2.2.2.log_bound h.1)
  filter_upwards [d.large] with m hm
  have hn := Cubic.volume m
  have hg := hm.1
  have hr := Real.log_nonneg (show 1 ≤ (Fintype.card (Cube m):ℝ)+1 by linarith only [hn])
  dsimp
  positivity

end SectorField

end Reduction

end Kondo
