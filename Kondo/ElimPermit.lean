module

public import Kondo.ElimFinite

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

variable [Fintype I]

/-- Entry conditions for the elimination of a frequency band. -/
structure Permit (C U : I → I → ℝ) (J : I → Poly I M)
    (d : I → I → ℝ) (b r p q : ℝ) : Prop where
  flip : ∀ i j, C j i = -C i j
  free : Gaussian C b
  hn : 0 ≤ b
  hr : 0 < r
  hp : 0 < p
  hq : 0 < q
  hd : ∀ i j, 0 ≤ d i j
  linear : ∀ i, ∑ j, |U i j| * (p*(1+d i j)) ≤ r/4
  source : ∀ i, budgetF (J i) (legCost q (b+r) (d i)) ≤ r/4

omit [Fintype I] in
theorem allow_tail (ht : 0 ≤ t) (hd : 0 ≤ d i y) (hf : f y ≤ f i + d i y)
    (W A : List I) :
    t + (1 + reach f ((y::W)++A)) ≤
    (1+d i y)*(t + (1 + reach f (W++i::A))) := by
  have hu := reach_nn f (W++i::A)
  have hv : reach f ((y::W)++A) ≤ reach f (W++i::A) + d i y := by
    apply reach_le (add_nonneg hu hd)
    intro z hz
    simp only [List.cons_append,List.mem_cons,List.mem_append] at hz
    rcases hz with rfl|h|h
    · exact hf.trans (add_le_add_left (in_reach f (by simp)) _)
    all_goals exact (in_reach f (by simp [h])).trans (le_add_of_nonneg_right hd)
  nlinarith only [hv,mul_nonneg hd (add_nonneg ht hu)]

omit [Fintype I] in
theorem allow_mark (ht : 0 ≤ t) (hf : ∀ y, f y ≤ f i + d i y)
    (W B A : List I) :
    t + (1 + reach f (W++(B++A))) ≤
    (1+reach (d i) B)*(t + (1 + reach f (W++i::A))) := by
  have hu := reach_nn f (W++i::A)
  have hd := reach_nn (d i) B
  have hv : reach f (W++(B++A)) ≤ reach f (W++i::A) + reach (d i) B := by
    apply reach_le (add_nonneg hu hd)
    intro z hz
    simp only [List.mem_append] at hz
    rcases hz with h|h|h
    · exact (in_reach f (by simp [h])).trans (le_add_of_nonneg_right hd)
    · exact (hf z).trans (add_le_add (in_reach f (by simp)) (in_reach _ h))
    exact (in_reach f (by simp [h])).trans (le_add_of_nonneg_right hd)
  nlinarith only [hv,mul_nonneg hd (add_nonneg ht hu)]

theorem Permit.hb (h : Permit C U J d b r p q) : 0 < b+r := add_pos_of_nonneg_of_pos h.hn h.hr

def density (q p : ℝ) (f : I → ℝ) (t : ℝ) (l : Key I M) (A : List I) :=
  unitCost q p l * (t + (1+reach f (l.2++A)))

theorem Permit.density_nn (h : Permit C U J d b r p q) (ht : 0 ≤ t)
    (f : I → ℝ) (l : Key I M) (A : List I) : 0 ≤ density q p f t l A :=
  mul_nonneg (unitCost_pos h.hq h.hp _).le
    (add_nonneg ht (add_nonneg zero_le_one (reach_nn _ _)))

end Reduction

end Kondo
