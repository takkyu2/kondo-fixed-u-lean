module

public import Kondo.TerminalTerms

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {I M : Type} {dt q s δ r T b a : ℝ}
  {C : I → I → ℝ} {V : I → Poly I M} {G : List M → List I → ℝ}
  {W : I → Wire I M} {d : I → I → ℝ} {m : List M} {Y : List I}
  {i : I} {F : ℝ → Matrix I I ℝ} {B A : Matrix I I ℝ}

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem raw_weighted (hd : 0 < dt) (A : Matrix I I ℝ) (C : I → I → ℝ) :
    raw dt (A * Matrix.of (weighted dt C)) = fun i j => (A * Matrix.of C) i j := by
  funext i j
  simp only [raw,Matrix.mul_apply,Matrix.of_apply,weighted,Finset.sum_div]
  exact sum_congr rfl fun _ _ => by field_simp

theorem Terminal.recover (hd : 0 < dt)
    (h : Terminal F (Matrix.of (weighted dt C)) B s b) (f : List I → ℝ)
    (Y : List I) (g : I → ℝ)
    (he : ∀ i, Wick.remainder C f i Y =
      (Matrix.of (weighted dt C) *ᵥ (g + B *ᵥ fun j => f (j::Y))) i) (i : I) :
    Wick.remainder (resolved dt C B) f i Y =
      ((dressing (Matrix.of (weighted dt C)) B * Matrix.of (weighted dt C)) *ᵥ g) i := by
  let X := fun j => f (j::Y)
  let A := Matrix.of (weighted dt C)
  let L := dressing A B
  let Z := fun j => Wick.cut C j Y f
  have hu : X-Z = A *ᵥ (g + B *ᵥ X) := funext he
  rw [mulVec_add,mulVec_mulVec] at hu
  have hx : (1-A*B) *ᵥ X = Z + A *ᵥ g := by
    rw [sub_mulVec,one_mulVec]
    exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp hu).trans (by abel))
  have hy := congrArg (fun v => L *ᵥ v) hx
  change L *ᵥ ((1-A*B) *ᵥ X) = L *ᵥ (Z + A *ᵥ g) at hy
  rw [mulVec_mulVec,h.left,one_mulVec,mulVec_add,mulVec_mulVec] at hy
  rw [Wick.remainder,resolved,raw_weighted hd,← multiplied_cut]
  exact sub_eq_of_eq_add' (congrFun hy i)

variable [Fintype M]

theorem Law.terminal (h : Law dt C id V G)
    (k : Terminal F (Matrix.of (weighted dt C)) (unmarked (cables V)) s b)
    (hd : 0 < dt) (m : List M) (i : I) (Y : List I) :
    let A := Matrix.of (weighted dt C)
    let B := unmarked (cables V)
    Wick.remainder (resolved dt C B) (G m) i Y =
      ∑ j, (dressing A B * A) i j * evalF (leftover V j) (insertions G id m Y) := by
  apply Terminal.recover hd k _ _ (fun j => evalF (leftover V j) (insertions G id m Y))
  intro j
  rw [h.root]
  exact sum_congr rfl fun l _ => congrArg (_ * ·) (split_eval V _ l)

end Reduction

end Kondo
