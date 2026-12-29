module

public import Kondo.ElimLaw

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

def restricted (I M : Type) [Fintype I] [Fintype M] :=
  {k : Key I M | k.1.length ≤ Fintype.card M ∧ k.2.length ≤ Fintype.card I}

instance (I M : Type) [Fintype I] [Fintype M] : Fintype ↥(restricted I M) :=
  ((List.finite_length_le M (Fintype.card M)).prod
    (List.finite_length_le I (Fintype.card I))).fintype

variable [Fintype I] [Fintype M]

theorem Step.long (h : Step C U J G) {k : Key I M} (hk : k ∉ restricted I M) (A) :
    G k A = 0 := by
  by_contra hn
  exact hk (h.finite k A hn)

theorem Step.rough (h : Step C U J G) (hq : 0 < q) (hp : 0 < p) (hr : 0 < r) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ k A, |G k A| ≤ c * unitCost q p k * r^A.length := by
  choose H hH hA using fun k => (h.skew k).finite hr
  let b := fun i : ↥(restricted I M) => H i.val / unitCost q p i.val
  have hb (i) : 0 ≤ b i := div_nonneg (hH _) (unitCost_pos hq hp _).le
  have hm := sum_nonneg (s := univ) (fun i _ => hb i)
  refine ⟨_,hm,?_⟩
  intro k A
  by_cases he : k ∈ restricted I M
  · have hu := single_le_sum (f := b) (fun i _ => hb i) (mem_univ ⟨k,he⟩)
    have hh : H k ≤ (∑ i, b i)*unitCost q p k := (div_le_iff₀ (unitCost_pos hq hp _)).mp hu
    exact (hA k A).trans (mul_le_mul_of_nonneg_right hh (by positivity))
  rw [h.long he,abs_zero]
  exact mul_nonneg (mul_nonneg hm (unitCost_pos hq hp _).le) (by positivity)

theorem upper_finite {w : Key I M → ℝ} (h : ∀ i, 0 ≤ w i) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ i ∈ restricted I M, w i ≤ a := by
  let v := fun k : ↥(restricted I M) => w k.val
  exact ⟨∑ i, v i,sum_nonneg fun _ _ => h _,fun i hi =>
    single_le_sum (f := v) (fun _ _ => h _) (mem_univ ⟨i,hi⟩)⟩

end Reduction

end Kondo
