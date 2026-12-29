module

public import Kondo.InletDiff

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

omit [Fintype V] in
theorem vacant_value (hp : Charged π {i} (spinTag none) f)
    (b : Gas.Config X Mark) (hb : ∀ x, π x = i → b x = none) : f b = 0 := by
  by_contra hn
  have h := hp b hn
  rw [totalTag,Finset.sum_singleton] at h
  have he : Gas.grade π i b = 0 := by
    unfold Gas.grade
    exact sum_eq_zero fun x _ => by by_cases hx : π x = i <;> simp [hx,hb,Gas.letter]
  exact spinTag_ne none (h.symm.trans he)

omit [Fintype X] [Fintype V] in
theorem vacant_unit {U : Finset X} (hx : x ∉ U)
    (he : ∀ u ∈ insert x U, addAt u none f (blank X Mark) = 1) :
    ∀ u ∈ U, addAt u none (vacant x f) (blank X Mark) = 1 := by
  intro u hu
  have hn : x ≠ u := fun hz => hx (hz.symm ▸ hu)
  simpa only [addAt_apply,blank,Gas.vacant,Function.update_of_ne hn,ite_true] using
    he u (mem_insert_of_mem hu)

end Curie

end Reduction

end Kondo
