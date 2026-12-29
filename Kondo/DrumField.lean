module

public import Kondo.EqualUnit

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

def glyph (o : V → ℕ) (x : Gas.Field V) := fieldOperator o (some x)

theorem glyph_eq (o : V → ℕ) (d t : Bool) (i : V) :
    glyph o (d,i,t) = orient d (c o i t) := rfl

theorem letters_append (o : V → ℕ) (U W : List (Gas.Field V)) :
    letters o (U ++ W) = letters o U * letters o W := by
  simp [letters]

theorem letters_one (o : V → ℕ) (x : Gas.Field V) : letters o [x] = glyph o x := by
  rw [letters_cons]
  exact mul_one _

theorem letters_three (o : V → ℕ) (x y z : Gas.Field V) :
    letters o [x,y,z] = glyph o x * glyph o y * glyph o z := by
  rw [letters_cons,letters_cons,letters_one,mul_assoc]
  rfl

def Triple (o : V → ℕ) (F : Op V →ₗ[ℝ] ℝ) (b : ℝ) :=
  (∀ x, |F (glyph o x)| ≤ b) ∧
    ∀ x y z, |F (glyph o x * glyph o y * glyph o z)| ≤ b*512^2

def Derives (o : V → ℕ) (A : Op V) (p : ℝ) :=
  ∀ (F : Op V →ₗ[ℝ] ℝ) (b : ℝ), 0 ≤ b → Triple o F b →
    ∀ x, |F (comm A (glyph o x))| ≤ p*b

end Chrono

end Reduction

end Kondo
