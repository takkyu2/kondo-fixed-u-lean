module

public import Kondo.SiteRGQuartic

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Gas Kondo.Gas.Hub

variable {X L I M : Type} {dt u g : ℝ} {G : List I → ℝ}
  {C : I → I → ℝ} {B : L → L → ℝ} {φ : X → ℝ} {s : List X}
  {x : X} {a b : Fork I} {T : Gas.Field X → I} {f : Obs X}

variable (C : I → I → ℝ) (z : I) (u : ℝ) (a b : Fork I)

theorem quartic_apply_left (h : Skew G) (ha : a ≠ none) :
    prependPair a (quartic u a b G) = prependPair a G := by
  rw [quartic_at,map_sub,map_smul,pair_square a (prependPair_skew h b) ha,smul_zero,sub_zero]

theorem quartic_apply_right (h : Skew G) (hb : b ≠ none) :
    prependPair b (quartic u a b G) = prependPair b G := by
  rw [quartic_at,pair_prependPair h,← quartic_at,quartic_apply_left _ _ _ h hb]

theorem root_quartic (h : Skew G) (ha : a ≠ none) (hb : b ≠ none) :
    root C z (quartic u a b G) =
      quartic u a b (root C z G) + grad4 C z u a b (quartic u a b G) := by
  simp only [grad4,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.comp_apply,
    quartic_apply_left _ _ _ h ha,quartic_apply_right _ _ _ h hb]
  rw [quartic_at,quartic_at,map_sub,map_smul,root_prependPair (prependPair_skew h b),
    root_prependPair h,map_add,← hit_prependPair h]
  module

end Reduction

end Kondo
