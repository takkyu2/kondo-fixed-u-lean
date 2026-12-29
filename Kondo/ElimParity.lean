module

public import Kondo.ElimMask
public import Kondo.ElimFilter

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Noise

variable {I M L : Type} {d : I → I → ℝ} {f g : I → ℝ}
  {a b h k p q r s t u v w z : ℝ} {A B W : List I} {m : List M} {i x y : I}
variable {C U : I → I → ℝ} {J : I → Poly I M} {G : Input I M}
  {v₀ : Poly I M} {L₀ : Key I M}

variable [Fintype I] [Fintype M]

variable {n : ℕ} {P Q : Poly I M}

theorem Exact.part (he : Exact C U J P Q) (ho : ∀ i, InSector 1 (J i))
    (hp : InSector n P) : Exact C U J P (Q.filter (sector n)) := by
  intro X hX
  have ht := he _ (hX.sieve ho n)
  rw [evalF_filter]
  have hb : (fun i => if sector n i then boundary X i else 0) = boundary (sieve n X) := by
    funext i
    by_cases h : i.2.length % 2 = n <;> simp [boundary,sieve,sector,h]
  rw [hb,ht]
  apply Finsupp.sum_congr
  intro i hi
  have hh : i.2.length % 2 = n := hp i hi
  simp [sample,sieve,hh]

theorem Permit.reduce (h : Permit C U J d b r p q)
    (hf : ∀ i j, f j ≤ f i + d i j)
    (ho : ∀ i, InSector 1 (J i)) (hp : InSector n P) :
    ∃ Q : Poly I M, InSector n Q ∧ Exact C U J P Q ∧
      budgetF Q (legCost q p f) ≤ budgetF P (legCost q (b+r) f) := by
  obtain ⟨Q,hq,he⟩ := h.project hf P
  refine ⟨Q.filter (sector n),?_,he.part ho hp,?_⟩
  · intro i hi
    rw [Finsupp.support_filter] at hi
    exact (mem_filter.mp hi).2
  exact (budgetF_part _ _ (fun i => (legCost_pos h.hq h.hp f i).le)).trans hq

end Reduction

end Kondo
