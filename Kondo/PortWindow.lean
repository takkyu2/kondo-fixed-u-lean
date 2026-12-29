module

public import Kondo.PortHigh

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

theorem Large.high (hB : Large m g) (hg : 0 < g) (hl : g ≤ 1/2^72)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) (hc : 2^59*g^2 ≤ T)
    (hh : 0 ≤ h) (hh' : h ≤ g^2/((4*m+6:ℕ):ℝ)) (c : Bool) :
    response g u T h c m ∈ Set.Icc 0 (128/((4*m+6:ℕ):ℝ)) := by
  apply hB.disordered hg hl hu hu' hc hh (hh'.trans ?_) c
  field_simp
  linarith only [hc,sq_pos_of_pos hg]

theorem Large.separate (hB : Large m g) :
    128/((4*m+6:ℕ):ℝ) < 0.0001 := by
  rw [div_lt_iff₀ (by positivity)]
  have hl : 10^7 ≤ ((4*m+6:ℕ):ℝ) :=
    by exact_mod_cast (show 10^7 ≤ 4*m+6 by have := hB.side; omega)
  linarith only [hl]

theorem gibbs_cont {V : Type} [Fintype V] {A : Op V} (ha : Aᵀ = A)
    (ht : 0 < T) (hp : 0 < partitionQ A T c) (X : Op V) :
    ContinuousAt (fun t => gibbs A t c X) T := by
  obtain ⟨L⟩ := Levels.exists_of_symm ha
  simp_rw [L.gibbs_eq]
  refine ContinuousAt.div (g:=fun t => partitionQ A t c)
    (f:=fun t => ∑ i, Real.exp (-L.e i/t) * L.rep (selectQ V c * X * selectQ V c) i i)
    ?_ ?_ hp.ne'
  · fun_prop (disch := positivity)
  simp_rw [L.part_eq]
  fun_prop (disch := positivity)

theorem response_cont (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T)
    (h : ℝ) (c : Bool) (m : ℕ) :
    ContinuousAt (fun t => response g u t h c m) T := by
  have he := gibbs_cont (V:=Cube m) (A:=magnetic m g u h) (c:=c) (magnetic_symm m g u h) ht (positive hg hu ht h c m) (M (cubeColor (m:=m)))
  exact he.div_const (Fintype.card (Cube m):ℝ)

end SectorField

end Reduction

end Kondo
