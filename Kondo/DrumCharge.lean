module

public import Kondo.DrumField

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

theorem Triple.cost (h : Triple o F b) (hb : 0 ≤ b) (x : Gas.Field V)
    (i : V) :
    |F (atSite i Kondo.charge * glyph o x)| ≤ 2^20*b ∧
      |F (glyph o x * atSite i Kondo.charge)| ≤ 2^20*b := by
  have he : atSite i Kondo.charge =
      glyph o (true,i,false) * glyph o (false,i,false) +
      glyph o (true,i,true) * glyph o (false,i,true) - 1 := by
    change _ = (c o i false)ᵀ * c o i false + (c o i true)ᵀ * c o i true - 1
    rw [number];abel
  rw [he,sub_mul,add_mul,one_mul,mul_sub,mul_add,mul_one,← mul_assoc,← mul_assoc]
  simp only [map_sub,map_add]
  constructor
  all_goals
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add (h.2 _ _ _) (h.2 _ _ _))) (h.1 x)).trans ?_)
    linarith only [hb]

def onsite (V : Type) [Fintype V] (u : ℝ) := Kondo.total V (vertex 0 u)

theorem split_zero (o : V → ℕ) (J : V → V → ℝ) (u : ℝ) :
    H o J 0 u = kinetic o J + onsite V u := rfl

end Chrono

end Reduction

end Kondo
