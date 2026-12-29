module

public import Kondo.InletRule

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

theorem Control.active_fee (H : Control A σ O ξ c dt β g b q s) (x : X) (z : Dir) :
    markExpense π (O x z) q s (spinScale q s) (toll c ∅) ≤ activeFee q s := by
  have ht (j : V) : toll c ∅ j = spinScale q s := by simp [toll,H.cost.scale]
  simp only [markExpense,ht,← Finset.sum_mul,activeFee]
  linarith only [mul_le_mul_of_nonneg_right
    (arrivals_sum π (H.rates.observables x z)) (spinScale_pos (q:=q) H.rates.scale).le]

theorem Control.direct (H : Control A σ O ξ c dt β g b q s)
    (hf : Gas.Good σ {i} f) (hx : π x = i) (y : Bool) :
    |A y (used x f) [] - ξ y x * A true (addAt x none f) []| ≤ dt*3*g*quiet q s := by
  have he : π x ∈ ({i} : Finset V) := mem_singleton.mpr hx
  refine H.part zero_le_one (fun _ => le_rfl) (plain_travels σ)
    (i:=i) (fun z => ⟨hf.add_mem he _,rfl⟩) (fun hh => ?_) ?_
  · rw [hh.2,mul_one]
    simpa using (H.bound y (W:=[]) hh.1 (by simp))
  intro z
  simp [markExpense,quiet]

end Curie

end Reduction

end Kondo
