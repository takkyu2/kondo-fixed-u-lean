module

public import Kondo.SiteRGRelay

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
variable {H : Gas.State X Mark I} {m : List (Token X)} {Y : List I}

variable [Fintype X]

theorem expansion_law (hc : ∀ x y, C y x = -C x y) (hs : Surface s)
    (T : Gas.Field X → I) (dt g u : ℝ) (φ : X → ℝ) (f : Obs X) :
    Law dt C T (interaction g u) (history (expand T s dt g u φ C) f) := by
  constructor
  · exact fun m => expand_skew C T u s hc (attach m f)
  · intro m W h
    refine attach_length (f := f) m (fun hh => h ?_)
    rw [history,hh,map_zero,Pi.zero_apply]
  intro m z Y
  let H := expand T s dt g u φ C
  change root C z (H (attach m f)) Y = _
  rw [expand_root C z T u s hc hs (attach m f),Finset.sum_apply]
  simp only [Fintype.sum_prod_type,Pi.add_apply,relay_at,slope4_at,interaction,evalF_add,mul_add]
  conv_rhs => rw [sum_comm]
  simp only [Finset.sum_add_distrib]

end Reduction

end Kondo
