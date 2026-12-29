module

public import Kondo.CubeChargeWindow
public import Kondo.MeasurementCold
public import Kondo.KuboPrice

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pinch

open Lieb

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y P : Op V} {g u T a b t : ℝ} {ω : Probe V}

open Reduction.SectorField Measurement

variable {m : ℕ}

set_option exponentiation.threshold 1024

theorem comparison (m : ℕ) (hg : 0 ≤ g) (hu : 0 < u) (hc : 3*g/4+u/2 ≤ 1) (ht : 0 < T)
    (f : Cube m → ℝ) :
    let A := H (ordering _) (cubeJ m) g u
    gibbs A T false (M f*M f) ≤ constant u T * gibbs A T true (M f*M f) := by
  have hh := profile m hg hu hc ht f (w := fun x => x*x) mul_self_nonneg
  simpa only [Readout.diag_M,diagonal_apply_eq,diagonal_mul_diagonal] using hh

theorem cold_mass (hB : Large m g) (hg : 0 < g) (hl : g ≤ 1/2^72)
    (hu : 0 < u) (hu' : u ≤ 1/2^253) (ht : 0 < T) (ht' : T ≤ g^2/160) :
    0.0004 / constant u T ≤ Fluct.second g u T true m := by
  have h1 := hB.square hg hl hu.le hu' ht ht'
  have h2 := comparison m hg.le hu (by linarith only [hl,hu']) ht cubeColor
  rw [div_le_iff₀' (constant_pos hu ht),Fluct.second,← mul_div_assoc]
  exact h1.trans (div_le_div_of_nonneg_right h2 (sq_nonneg _))

theorem probability (hB : Large m g) (hg : 0 < g) (hl : g ≤ 1/2^72)
    (hu : 0 < u) (hu' : u ≤ 1/2^253) (ht : 0 < T) (ht' : T ≤ g^2/160)
    (a : ℝ) : 2*(0.0004-a^2)/constant u T ≤ tail g u T a true m := by
  have hw := Measurement.active hg.le hu.le ht false m
  have hx := cutoff_bound hw (cube_bip m).1 a
  dsimp only at hx
  rw [← symmetric,same] at hx
  have hb := hB.square hg hl hu.le hu' ht ht'
  have hn := sq_pos_of_pos (Cubic.volume m)
  have hh := dominate (cubic m hg.le hu.le (by linarith only [hl,hu'])) (cube_bip m) hu ht
    (Fluct.zero_pos hg.le hu.le ht true m) (Fluct.zero_pos hg.le hu.le ht false m)
    cubeColor (cutoff_pos (a*(Fintype.card (Cube m):ℝ)))
  dsimp only at hh
  rw [same] at hh
  apply (div_le_iff₀' (constant_pos hu ht)).mpr
  apply le_trans _ hh
  apply le_of_mul_le_mul_right _ hn
  rw [le_div_iff₀ hn] at hb
  linear_combination 2 * (hb.trans hx)

end Pinch

end Kondo
