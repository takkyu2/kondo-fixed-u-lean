module

public import Kondo.DrumRate

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Chrono

open Slab

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y S : Op V} {a b p q r T g u : ℝ} {i j : V} {d t : Bool}
  {k n : ℕ} {F ω : Op V →ₗ[ℝ] ℝ} {x : Gas.Field V} {W U : List (Gas.Field V)}

def flank (F : Op V →ₗ[ℝ] ℝ) (X Y : Op V) :=
  (F.comp (LinearMap.mulRight ℝ Y)).comp (LinearMap.mulLeft ℝ X)

theorem flank_word (F : Op V →ₗ[ℝ] ℝ) (o : V → ℕ) (L D R : List (Gas.Field V)) :
    flank F (letters o L) (letters o R) (letters o D) =
      F (letters o (L ++ D ++ R)) := by
  rw [letters_append,letters_append];rfl

theorem Trial.triple (h : Trial o (k+1) F b) (he : (U.length+1+W.length)%2 = 1)
    (hl : U.length+1+W.length ≤ 2*k) :
    Triple o (flank F (letters o U) (letters o W)) (b*512^(U.length+1+W.length)) := by
  constructor
  · intro x
    rw [← letters_one,flank_word]
    simpa only [List.length_append,List.length_singleton] using
      h (U ++ [x] ++ W) (by simp;omega) (by simp;omega)
  intro x y z
  rw [← letters_three,flank_word,mul_assoc,← pow_add]
  have hf := h (U ++ [x,y,z] ++ W) (by simp;omega) (by simp;omega)
  simpa only [List.length_append,show [x,y,z].length = 3 by rfl,
    show U.length+3+W.length = U.length+1+W.length+2 by omega] using hf

end Chrono

end Reduction

end Kondo
