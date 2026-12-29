module

public import Kondo.PortMoment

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

theorem Large.crossing (hB : Large m g) (hg : 0 < g) (hl : g ≤ 1/2^72)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^253)
    (hh : 2^12*g^2/((4*m+6:ℕ):ℝ)^2 ≤ h) (hh' : h ≤ g^2/((4*m+6:ℕ):ℝ)) (c : Bool)
    {r : ℝ} (hr : r ∈ Set.Ioo (128/((4*m+6:ℕ):ℝ)) 0.00012) :
    ∃ t ∈ Set.Ioo (g^2/160) (2^59*g^2),
      response g u t h c m = r ∧ ∀ T, t < T → response g u T h c m < r := by
  let f := fun T => response g u T h c m
  have hp : 0 < g^2/160 := by positivity
  have ha := hB.ordered hg hl hu hu' hp le_rfl hh c
  have h₀ : 0 < h := lt_of_lt_of_le (by positivity) hh
  refine last_crossing (f:=f) (by linarith only [hp]) ?_ (hr.2.trans_le ha) ?_
  · exact fun t ht => (response_cont hg.le hu (hp.trans_le ht.1) h c m).continuousWithinAt
  exact fun _ ht => lt_of_le_of_lt (hB.high hg hl hu hu' ht h₀.le hh' c).2 hr.1

theorem vanishing (G U Θ : ℕ → ℝ) (c : ℕ → Bool)
    (he : ∀ᶠ m : ℕ in atTop, 0 < G m ∧ G m ≤ 1/2^72 ∧ 0 ≤ U m ∧ U m ≤ 1/2^253 ∧
      2*10^21 ≤ (m:ℝ)*G m ∧ 2^59*(G m)^2 ≤ Θ m) :
    Tendsto (fun m => response (G m) (U m) (Θ m) ((G m)^2/((4*m+6:ℕ):ℝ)) (c m) m)
      atTop (𝓝 0) := by
  have hx : ∀ᶠ m : ℕ in atTop,
      response (G m) (U m) (Θ m) ((G m)^2/((4*m+6:ℕ):ℝ)) (c m) m ∈
        Set.Icc 0 (128/((4*m+6:ℕ):ℝ)) := by
    filter_upwards [he,eventually_ge_atTop (10^64)] with m hm hl
    obtain ⟨hg,hg',hu,hu',hk,ht⟩ := hm
    exact (show Large m (G m) from ⟨hl,hk⟩).high hg hg' hu hu' ht (by positivity) le_rfl (c m)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (vanishes 128)
    (hx.mono fun _ h => h.1) (hx.mono fun _ h => h.2)

end SectorField

end Reduction

end Kondo
