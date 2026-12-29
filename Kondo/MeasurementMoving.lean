module

public import Kondo.MeasurementBox
public import Kondo.FluctPrice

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

open Tiling

def rate (g u T s : ℝ) := (freeBulk g u T 0 - freeBulk g u T (2*T*s))/(2*T*s)

theorem direction (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T)
    (hl : Tendsto θ atTop (𝓝 T)) (c : ℕ → Bool) (hs : 0 < s) :
    Tendsto (fun m => gap g u (θ m) s (c m) m/(2*θ m*s)) atTop (𝓝 (rate g u T s)) := by
  have hb := (hl.const_mul 2).mul_const s
  exact ((Fluct.moving_field hg hu ht hl c (tendsto_const_nhds (x:=0))).sub (Fluct.moving_field hg hu ht hl c hb)).div
    hb (by positivity)

theorem rate_zero (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) :
    Tendsto (rate g u T) (𝓝[>] 0) (𝓝 (cubeMagnetization g u T)) := by
  have he : Tendsto (fun x : ℝ => 2*T*x) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_zero] using
        (tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi (0:ℝ))
          ((continuous_const.mul continuous_id).tendsto (0:ℝ)) :
          Tendsto (fun x : ℝ => 2*T*x) (𝓝[>] 0) (𝓝 (2*T*0)))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_pos (by positivity) hx
  exact (Tiling.derivative hg hu ht).comp he

end Measurement

end Kondo
