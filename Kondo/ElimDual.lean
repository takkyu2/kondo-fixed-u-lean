module

public import Kondo.ElimMap
public import Kondo.ElimControl
public import Kondo.WickDual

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

theorem Permit.word (h : Permit C U J d b r p q)
    (hf : ∀ i j, f j ≤ f i + d i j) (k : Key I M) :
    ∃ P : Poly I M, budgetF P (legCost q p f) ≤ legCost q (b+r) f k ∧
      ∀ G, Step C U J G → evalF P (boundary G) = sample G k := by
  let Y := {z : Input I M // Step C U J z}
  let D := ↥(restricted I M)
  let B (l : D) (z : Y) := boundary z.val l.val
  let R (z : Y) := sample z.val k
  have hh (Z : (Y → ℝ) →L[ℝ] ℝ) (hz : ∀ l : D, |Z (B l)| ≤ legCost q p f l.val) :
      |Z R| ≤ legCost q (b+r) f k := by
    have hs := Step.map (F := fun z : Y => z.val) (fun z => z.property) Z.toLinearMap
    apply h.test hs hf _ k
    intro u
    by_cases hu : u ∈ restricted I M
    · exact hz ⟨u,hu⟩
    unfold boundary
    dsimp only
    rw [hs.long hu,abs_zero]
    exact (legCost_pos h.hq h.hp _ _).le
  obtain ⟨c,hc,he⟩ := dual_source (fun l : D => legCost_pos h.hq h.hp f l.val)
    (legCost_pos h.hq h.hb f k) B R hh
  refine ⟨∑ i : D, Finsupp.single i.val (c i),?_,?_⟩
  · apply le_trans (budgetF_sum _ _ (fun i => (legCost_pos h.hq h.hp f i).le))
    simpa only [budgetF_single] using hc
  intro X hx
  have hu := congrFun he (⟨X,hx⟩ : Y)
  simpa only [evalF_sum,evalF_single,B,R,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hu

def Exact (C U : I → I → ℝ) (J : I → Poly I M) (P Q : Poly I M) : Prop :=
  ∀ G, Step C U J G → evalF Q (boundary G) = evalF P (sample G)

theorem Permit.project (h : Permit C U J d b r p q)
    (hf : ∀ i j, f j ≤ f i + d i j) (P : Poly I M) :
    ∃ Q : Poly I M, budgetF Q (legCost q p f) ≤ budgetF P (legCost q (b+r) f) ∧
      Exact C U J P Q := by
  choose H hH he using h.word hf
  refine ⟨bindF P H,?_,?_⟩
  · exact (budgetF_bind P H (fun i => (legCost_pos h.hq h.hp f i).le)).trans
      (budgetF_mono _ (fun i _ => hH i))
  intro G hG
  simp only [evalF_bind,he _ _ hG]

end Reduction

end Kondo
