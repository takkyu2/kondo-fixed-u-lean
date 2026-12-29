module

public import Kondo.InletCost

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Curie

open Kondo.Gas

variable {X V : Type} [Fintype X] [Fintype V] {π : X → V}
  {q s g dt T h b η a β : ℝ} {Z : VertexPoly X} {O : X → Dir → VertexPoly X}
  {i j : V} {x : X} {c : Rates X V} {σ : Spins π} {S R B : Finset V}
  {f F : Obs X} {A : Bool → SpinState X} {ξ : Bool → X → ℝ} {y : Bool}
  {P : Finset V → Obs X → Gas.Tag → ℝ → Prop} {t : V → ℝ}

def shift (η g q s : ℝ) := 4*η + 3*g*quiet q s

theorem Control.full (H : Control A σ O ξ c dt β g b q s)
    (hf : Gas.Good σ {i} f) (hx : π x = i) :
    |A true (used x f) []| ≤ |ξ true x| * 4 + dt*(3*g*quiet q s) := by
  have h : |A true (addAt x none f) []| ≤ 4 := by
    simpa only [List.length_nil,pow_zero,one_mul,vol_single] using
      H.bound true (W:=[]) (hf.add_mem (mem_singleton.mpr hx) none) (by simp)
  have he : |ξ true x * A true (addAt x none f) []| ≤ |ξ true x| * 4 := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have hh := (abs_add_le _ _).trans (add_le_add (H.direct hf hx true) he)
  rw [sub_add_cancel] at hh
  exact hh.trans_eq (by ring)

def centered (A : SpinState X) : Obs X →ₗ[ℝ] ℝ :=
  ((LinearMap.proj []).comp A) - LinearMap.proj (blank X Mark)

omit [Fintype X] [Fintype V] in
theorem centered_apply (A : SpinState X) (f : Obs X) :
    centered A f = A f [] - f (blank X Mark) := rfl

omit [Fintype X] [Fintype V] in
theorem centered_used (A : SpinState X) (f : Obs X) (x : X) :
    centered A (used x f) = A (used x f) [] := by
  simp [centered_apply,used_apply,blank]

end Curie

end Reduction

end Kondo
