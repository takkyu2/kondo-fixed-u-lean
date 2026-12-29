module

public import Kondo.CubeMagnetizationLimit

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

/-- An explicit volume condition, also usable along a sequence of couplings. -/
structure Large (m : ℕ) (g : ℝ) : Prop where
  side : 10^64 ≤ m
  scale : 2*10^21 ≤ (m:ℝ)*g

theorem Large.walk (h : Large m g) (hg : 0 < g) (hl : g ≤ 1/2^72) :
    CWalk.Size m (g/20) :=
  ⟨by positivity,by linarith only [hl],h.side,by linarith only [h.scale]⟩

theorem Large.length (h : Large m g) : 10^6 ≤ ((4*m+6:ℕ):ℝ) := by
  exact_mod_cast (show 10^6 ≤ 4*m+6 by have := h.side; omega)

theorem Large.coupling (h : Large m g) (hg : 0 < g) : 100 ≤ ((4*m+6:ℕ):ℝ)*g := by
  push_cast
  linarith only [h.scale,hg]

theorem Large.square (h : Large m g) (hg : 0 < g) (hl : g ≤ 1/2^72)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) (ht : 0 < T) (ht' : T ≤ g^2/160) :
    let ω := gibbs (H (ordering _) (cubeJ m) g u) T false
    0.0004 ≤ ω (M cubeColor * M cubeColor) / (Fintype.card (Cube m):ℝ)^2 := by
  by_cases hs : g ≤ 1/2^250
  · exact Window.normalized (Chrono.fixed_grand (h.walk hg hl) hg hs ⟨hu,hu'⟩ ht ht')
  have hx : u ≤ g/8 := by linarith only [hs,hu']
  exact Window.normalized (Rep.grand (h.walk hg hl) (Rep.cube m hg hl hu hx) ht ht')

end SectorField

end Reduction

end Kondo
