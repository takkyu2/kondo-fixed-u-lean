module

public import Kondo.SiteRGRead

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

variable [Fintype X]

def identityRow (I : Type) [DecidableEq I] (i j : I) : ℝ := if i = j then 1 else 0

theorem no_lift {F : Gas.Field X → Gas.Field X → ℝ}
    (h : Reproduces C T F) (x y : Gas.Field X ⊕ I) :
    C (x.elim T id) (y.elim T id) = extend F (identityRow _) C T x y := by
  rcases x with i|a <;> rcases y with j|b
  · exact h.2 _ _
  · simp [extend,identityRow]
  · simp [extend,identityRow,h.1 (T j)]
  rfl

theorem initial_eq {F : Gas.Field X → Gas.Field X → ℝ}
    (h : Reproduces C T F) (s : List X) (dt g u : ℝ) (φ : X → ℝ) (f : Obs X)
    (m : List (Token X)) (Y : List I) :
    unfoldWeight (seed s dt g u φ f) F (identityRow _) C T m Y =
      expand T s dt g u φ C (attach m f) Y := by
  rw [unfoldWeight,← seed_read]
  apply congrArg (seed _ _ _ _ _ _ _)
  funext A
  have hv := pf_map C (Sum.elim T id) (A.map Sum.inl ++ Y.map Sum.inr) (no_lift h)
  simpa only [readout,List.map_append,List.map_map,Function.comp_def,Sum.elim_inl,
    Sum.elim_inr,id_eq,(show Y.map (fun x => x) = Y from List.map_id _)] using hv.symm

end Reduction

end Kondo
