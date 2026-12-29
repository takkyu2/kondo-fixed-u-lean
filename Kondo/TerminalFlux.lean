module

public import Kondo.TerminalFactor

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Noise

variable {I J D : Type} {C : I → I → ℝ} {G : List I → ℝ}
  {p : J → I} {a : J → ℝ} {K : J → J → ℝ} {W : List J}
  {r b m t : ℝ}

theorem double_pick (W : List J) (f : J → J → List J → ℝ)
    (h : ∀ i j w, f i j w = f j i w) : pick W (fun i w => pick w (f i)) = 0 := by
  have he := pick_flip W f
  have hx : (fun j w => pick w (fun i => f i j)) = fun j w => pick w (f j) := by
    funext j w
    exact congrArg (pick w) (funext fun i => funext (h i j))
  rw [hx] at he
  linarith

/-- Only the alternating part enters the interpolation. The actual
Schwinger-Dyson error may be tested with the unsymmetrized inverse. -/
theorem flux_asym (p : J → I) (a : J → ℝ) (K : J → J → ℝ) (t : ℝ)
    (C : I → I → ℝ) (G : List I → ℝ) (W : List J) :
    flux p a (fun i => t*a i) K (asym C) G W = flux p a (fun i => t*a i) K C G W := by
  let f (i j : J) (w : List J) :=
    a i * ((t*a j * (C (p i) (p j) - asym C (p i) (p j))) *
      Noise.mix p (fun k => t*a k) K w G)
  have hh := double_pick W f (fun i j w => by unfold f asym;ring)
  have he (i : J) (w : List J) :
      a i * Noise.mix p (fun k => t*a k) K w (Wick.remainder (asym C) G (p i)) -
      a i * Noise.mix p (fun k => t*a k) K w (Wick.remainder C G (p i)) = pick w (f i) := by
    rw [mix_remainder,mix_remainder,← mul_sub,sub_sub_sub_cancel_left,← pick_sub,
      ← pick_mul]
    apply congrArg (pick w)
    funext j u
    unfold f
    ring
  unfold flux
  rw [← sub_eq_zero,← pick_sub]
  simp_rw [he]
  exact hh

end Reduction

end Kondo
