module

public import Kondo.SiteRGSeed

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

theorem product4_read (s : List X) (T : Gas.Field X → I) (Y : List I)
    (A : List (Gas.Field X) → ℝ) (B : List I → ℝ)
    (he : ∀ W, A W = B (W.map T ++ Y)) (W : List (Gas.Field X)) :
    product4 id u s A W = product4 T u s B (W.map T ++ Y) := by
  induction s generalizing W with
  | nil => exact he W
  | cons x s ih =>
    simp only [product4_cons,quartic_at,twin,prependPair_at,Pi.sub_apply,Pi.smul_apply,ih,
      List.map_cons,List.cons_append,id_eq]

theorem seed_read (T : Gas.Field X → I) (C : I → I → ℝ) (Y : List I) (f : Obs X)
    (m : List (Token X)) :
    seed s dt g u φ f m (readout T C Y) =
      expand T s dt g u φ C (attach m f) Y := by
  exact product4_read s T Y _ _ (sow_read T C Y (attach m f)) []

theorem seed_pf (F : Gas.Field X → Gas.Field X → ℝ) (f : Obs X)
    (m : List (Token X)) :
    seed s dt g u φ f m (pf F) = expand id s dt g u φ F (attach m f) [] := by
  have he : readout id F [] = pf F := by ext; simp [readout]
  rw [← he]
  exact seed_read _ _ _ _ _

theorem unfolded (F P : Gas.Field X → Gas.Field X → ℝ) (B : I → I → ℝ) (T : Gas.Field X → I)
    (s : List X) (dt g u : ℝ) (φ : X → ℝ) (f : Obs X) (m : List (Token X)) (Y : List I)
    [Fintype X] :
    unfoldWeight (seed s dt g u φ f) F P B T m Y =
      expand Sum.inl s dt g u φ (extend F P B T) (attach m f) (Y.map Sum.inr) :=
  seed_read _ _ _ _ _

end Reduction

end Kondo
