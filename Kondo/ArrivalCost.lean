module

public import Kondo.ArrivalInfluence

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

variable {X V : Type} {π : X → V} {q s r g u dt T h b d e a M β : ℝ}
  {Z : VertexPoly X} {O : X → Dir → VertexPoly X} {z : Dir} {l : List (Token X)}
  {i j : V} {t : V → ℝ} {x : X} {c : Rates X V}

variable [Fintype X] [Fintype V]

structure SpinCost (π : X → V) (O : X → Dir → VertexPoly X) (dt g q s : ℝ)
    (c : Rates X V) : Prop where
  stable : Stable c π (highPrice s)
  scale : c.δ = spinScale q s
  mass : ∀ i, ∑ j, c.D i j ≤ 2
  visits : ∀ B i, ∑ j, influence π O dt g i j * toll c B j ≤ toll c B i / 16

theorem SpinRates.cost (h : SpinRates π O dt β g b q s) :
    ∃ c, SpinCost π O dt g q s c := by
  obtain ⟨D,hn,hi,hr,hD⟩ := matrix_charge h.nn h.row
  let c : Rates X V := ⟨0,0,spinScale q s,0,0,D⟩
  have hχ := spinScale_pos (q:=q) h.scale
  refine ⟨c,⟨?_,rfl,hr,charge_cost h.row hD hχ.le⟩⟩
  have hs := h.scale
  refine ⟨mul_pos (by norm_num) (amp_pos hs),le_rfl,le_rfl,hχ,fun _ _ => le_rfl,fun _ _ => le_rfl,
    hn,hi,?_,?_,?_,?_,?_,?_⟩
  · simp [c]
  · simp [c]
  · simpa [c] using (show ∀ (_ : X) (_ : V), 0 ≤ spinScale q s from fun _ _ => hχ.le)
  · intro i
    simp [baseCost,c]
    positivity
  · simp [roundTrip,c]
  intro B i
  have he : 0 ≤ toll c B i := add_nonneg hχ.le (sum_nonneg fun j _ => hn i j)
  simpa [roundTrip,c,toll] using (div_nonneg he (by norm_num : (0:ℝ) ≤ 16))

theorem SpinCost.discount (h : SpinCost π O dt g q s c) :
    TicketMap (fun i j => c.D i j / 2) := by
  refine ⟨fun i j => div_nonneg (h.stable.D0 i j) (by norm_num),fun i => ?_⟩
  rw [← Finset.sum_div]
  linarith only [h.mass i]

end Reduction

end Kondo
