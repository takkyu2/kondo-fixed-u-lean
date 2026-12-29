module

public import Kondo.ArrivalSpin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Gas

variable {X I : Type} {dt T u g s q δ : ℝ} {φ : X → ℝ} {L : List X}
  {F R K : Gas.Field X → Gas.Field X → ℝ}
  {O : X → Dir → VertexPoly X} {V : Gas.Field X → VertexPoly X}

variable [Fintype X] {A B : SpinState X} {f : Obs X} {x : X} {a b r : ℝ}

def ExactState (dt : ℝ) (K : Gas.Field X → Gas.Field X → ℝ) (V : Gas.Field X → VertexPoly X)
    (A : SpinState X) := ∀ f, Law dt K id V (history A f)

theorem ExactState.skew (h : ExactState dt K V A) : SkewState A :=
  fun f => (h f).skew []

theorem ExactState.scale (h : ExactState dt K V A) (a : ℝ) : ExactState dt K V (a • A) := by
  intro f
  have hv := h f
  refine ⟨?_,?_,?_⟩
  · intro l X Y Z
    change a * history A f l ((X++Y)++Z) = _ * (a * history A f l ((Y++X)++Z))
    rw [hv.skew l X Y Z,mul_left_comm]
  · intro l W hn
    exact hv.finite l W (right_ne_zero_of_mul (show a * history A f l W ≠ 0 from hn))
  intro l i W
  have he : Wick.remainder K (history (a • A) f l) i W =
      a * Wick.remainder K (history A f l) i W := by
    rw [Wick.remainder,Wick.remainder,mul_sub]
    exact congrArg (_ - ·) (cut_factor K i W (history A f l) a)
  rw [he,hv.root,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_left_comm,← evalF_factor]
  rfl

theorem ExactState.sub (h : ExactState dt K V A) (k : ExactState dt K V B) :
    ExactState dt K V (A-B) := by
  intro f
  have hv := h f
  have hu := k f
  refine ⟨?_,?_,?_⟩
  · intro l X Y Z
    simp only [history,LinearMap.sub_apply,Pi.sub_apply,mul_sub]
    exact congrArg₂ (· - ·) (hv.skew l X Y Z) (hu.skew l X Y Z)
  · intro l W hn
    exact attach_length (f:=f) l fun he => hn (by simp [history,he])
  intro l i W
  have he : Wick.remainder K (history (A-B) f l) i W =
      Wick.remainder K (history A f l) i W - Wick.remainder K (history B f l) i W := by
    unfold Wick.remainder
    rw [show history (A-B) f l = fun Y => history A f l Y - history B f l Y by rfl,cut_sub]
    ring
  rw [he,hv.root,hu.root,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [← mul_sub,← evalF_diff]
  rfl

end Reduction

end Kondo
