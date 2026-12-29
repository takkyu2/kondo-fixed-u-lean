module

public import Kondo.QuayValue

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

theorem nonneg (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (h : ℝ) (c : Bool) (m : ℕ) :
    0 ≤ freeBox g u T 0 c m - freeBox g u T h c m := by
  have he := compare hg hu ht h 0 c m
  rw [response_zero,mul_zero,add_zero] at he
  exact sub_nonneg.mpr he

theorem increasing (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T)
    (c : Bool) (m : ℕ) : Monotone (fun h => response g u T h c m) := by
  intro x y he
  rcases he.eq_or_lt with rfl|hlt
  · exact le_rfl
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
  dsimp
  linarith only [compare hg hu ht x y c m,compare hg hu ht y x c m]

def slope (g u T h : ℝ) (c : Bool) (m : ℕ) :=
  (freeBox g u T 0 c m - freeBox g u T h c m)/h

theorem trap (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (hh : 0 < h) (c : Bool) (m : ℕ) :
    slope g u T h c m ≤ response g u T h c m ∧
    response g u T h c m ≤ 2*slope g u T (2*h) c m - slope g u T h c m := by
  unfold slope
  constructor
  · rw [div_le_iff₀ hh]
    linarith only [compare hg hu ht 0 h c m]
  rw [show ∀ a : ℝ, 2*(a/(2*h)) = a/h by intro a;field_simp,← sub_div,le_div_iff₀ hh]
  linarith only [compare hg hu ht (2*h) h c m]

end SectorField

end Reduction

end Kondo
