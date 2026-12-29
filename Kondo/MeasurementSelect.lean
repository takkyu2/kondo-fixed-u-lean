module

public import Kondo.MeasurementSeparate

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Measurement

open Thermo Readout OrderingField

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A B X : Op V} {g u T t h s r : ℝ} {c : Bool} {m : ℕ}
variable {a b d v : ℝ} {θ : ℕ → ℝ}

open Reduction.SectorField

set_option exponentiation.threshold 1024

def standard (m : ℕ) := 0.000001/((Fintype.card (Cube m):ℝ)+1)
def crossing (g u : ℝ) (c : Bool) (m : ℕ) (x : ℝ) :=
  tail g u x 0.0199 c m = standard m ∧ ∀ T, x < T → tail g u T 0.0199 c m < standard m

theorem selected (hB : Large m g) (hg : 0 < g) (hl : g ≤ 1/2^73)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) (c : Bool) :
    ∃ t ∈ Set.Ioo (g^2/160) (360*g^2), crossing g u c m t := by
  let f := fun T => tail g u T 0.0199 c m
  have hp : 0 < g^2/160 := by positivity
  refine last_crossing (f:=f) (by linarith only [hp]) ?_ ?_ ?_
  · intro t ht
    exact (gibbs_cont (H_trans _ _ _ _ cube_symm) (hp.trans_le ht.1)
      (Fluct.zero_pos hg.le hu (hp.trans_le ht.1) c m) (event 0.0199 m)).continuousWithinAt
  · apply (div_lt_iff₀' (by positivity)).mpr
    exact lt_of_lt_of_le (by norm_num : (0.000001:ℝ) < 2*(0.0004-0.0199^2))
      (cold hB hg (hl.trans (by norm_num)) hu hu' hp le_rfl 0.0199 c)
  exact fun _ hc => (hot hg hl hu hu' hc m c).trans_lt (separate hB hg)

end Measurement

end Kondo
