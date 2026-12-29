module

public import Kondo.PortPressure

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

theorem slope_upper {L x : ℝ} (hL : 0 < L) (ht : 0 < T)
    (hh : h ≤ T/(16*L))
    (hv : (T/(8*L)-h)*x ≤ 256*(T/(8*L))/T*(T/(8*L)) + 4*T/L^2) :
    x ≤ 128/L := by
  have hp : 0 < T/(8*L)-h := by
    rw [sub_pos]
    exact hh.trans_lt (by gcongr; linarith only [hL])
  apply le_of_mul_le_mul_left _ hp
  apply hv.trans
  field_simp at hh ⊢
  linarith only [hh]

theorem Large.disordered (hB : Large m g) (hg : 0 < g) (hl : g ≤ 1/2^72)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) (hc : 2^59*g^2 ≤ T)
    (hh : 0 ≤ h) (hh' : h ≤ T/(16*((4*m+6:ℕ):ℝ))) (c : Bool) :
    response g u T h c m ∈ Set.Icc 0 (128/((4*m+6:ℕ):ℝ)) := by
  let L := ((4*m+6:ℕ):ℝ)
  have hL : 0 < L := by unfold L; positivity
  have ht := lt_of_lt_of_le (by positivity) hc
  have hx : T/(8*L) ≤ 2^23*g*T := by
    have he : 100 ≤ L*g := hB.coupling hg
    field_simp
    linarith only [he]
  refine ⟨(response_zero g u T c m).ge.trans (increasing hg.le hu ht c m hh),
    slope_upper hL ht hh' ?_⟩
  have hp := gain hg hl hu hu' hc (by positivity) hx c m
  linarith only [hp,compare hg.le hu ht (T/(8*L)) h c m,nonneg hg.le hu ht h c m]

end SectorField

end Reduction

end Kondo
