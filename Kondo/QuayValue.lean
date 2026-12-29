module

public import Kondo.QuayTangent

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

def response (g u T h : ℝ) (c : Bool) (m : ℕ) :=
  gibbs (magnetic m g u h) T c (M cubeColor)/(Fintype.card (Cube m):ℝ)

theorem response_zero (g u T : ℝ) (c : Bool) (m : ℕ) : response g u T 0 c m = 0 := by
  simp only [response,magnetic,zero_smul,sub_zero,iso_zero (thermal_rotation _ _ _ _ _ _),zero_div]

theorem field_tangent {V : Type} [Fintype V] (o : V → ℕ) (J : V → V → ℝ) (f : V → ℝ)
    (ht : 0 < T) (g u s h : ℝ) (c : Bool)
    (ha : ∀ x : ℝ, (H o J g u - x • M f)ᵀ = H o J g u - x • M f)
    (hp : ∀ x : ℝ, 0 < partitionQ (H o J g u - x • M f) T c) :
    energyQ (H o J g u - s • M f) T c ≤ energyQ (H o J g u - h • M f) T c +
      (h-s)*gibbs (H o J g u - h • M f) T c (M f) := by
  have hq : totalQ V * (H o J g u - h • M f) =
      (H o J g u - h • M f) * totalQ V := by
    rw [Matrix.mul_sub,Matrix.sub_mul,charge_H,mul_smul_comm,smul_mul_assoc,M_Q]
  have he := tangentQ (ha h) (ha s) ht hq (hp h) (hp s)
  rwa [sub_sub_sub_cancel_left,← sub_smul,map_smul,smul_eq_mul] at he

theorem positive (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (h : ℝ) (c : Bool) (m : ℕ) :
    0 < partitionQ (magnetic m g u h) T c := by
  have hp := Thermo.normal (magnetic_symm m g u h) T
  cases c
  · exact hp
  exact pos_of_mul_pos_right (hp.trans_le
    (insert_ratio (ordering_injective _) cube_symm (cube_bip m) hg hu ht cubeColor h))
    (by positivity)

theorem compare (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (s h : ℝ) (c : Bool) (m : ℕ) :
    freeBox g u T s c m ≤ freeBox g u T h c m + (h-s) * response g u T h c m := by
  have hh := field_tangent (ordering _) (cubeJ m) cubeColor ht g u s h c
    (magnetic_symm m g u) (fun x => positive hg hu ht x c m)
  rw [response,← mul_div_assoc]
  unfold freeBox
  rw [← add_div]
  exact div_le_div_of_nonneg_right hh (Cubic.volume m).le

end SectorField

end Reduction

end Kondo
