module

public import Kondo.InletProbe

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

omit [Fintype X] [Fintype V] in
theorem field_sharp (π : X → V) {f : V → ℝ} (hf : ∀ i, |f i| ≤ 1)
    (hh : 0 < h) (hd : 0 < dt) (x : X) :
    |fieldAmp π f h dt x| ≤ dt*(h/2) := by
  rw [fieldAmp,abs_div,abs_mul,abs_of_pos (mul_pos hd hh),abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [mul_le_mul_of_nonneg_left (hf (π x)) (mul_pos hd hh).le]

omit [Fintype V] in
theorem field_sum (π : X → V) (f : V → ℝ) (i : V)
    (ht : ∑ _x ∈ slots π i, dt = β) (hh : 0 < h) (b : ℝ) :
    (∑ x ∈ slots π i, contrastField (b/(h/2)) (fieldAmp π f h dt) false x) =
      b*β*f i := by
  have he := Finset.sum_congr (s₁:=slots π i) rfl
    (f:=fun x => contrastField (b/(h/2)) (fieldAmp π f h dt) false x)
    (g:=fun _ => b*dt*f i) (fun x hx => by
      simp only [contrastField,Bool.false_eq_true,ite_false,fieldAmp,(mem_slots x).mp hx]
      field_simp)
  rw [he,← Finset.sum_mul,← Finset.mul_sum,ht]

end Curie

end Reduction

end Kondo
