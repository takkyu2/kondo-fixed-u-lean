module

public import Kondo.InletSlots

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

theorem Control.propagate (H : Control A σ O ξ c dt β g b q s)
    (hφ : (∑ x ∈ slots π i, |ξ true x|) ≤ β*η)
    (hF : Gas.Good σ ∅ F) (h₀ : F (blank X Mark) = 1)
    (h₁ : A true F [] = 1) (U : Finset X) (hU : U ⊆ slots π i)
    (hf : Gas.Good σ {i} f) (hp : Charged π {i} (spinTag none) f)
    (he : ∀ u ∈ U, addAt u none f (blank X Mark) = 1)
    (hz : ∀ w, (∀ u ∈ U, w u = none) → f w = 0) :
    |A false f [] - ∑ x ∈ U, ξ false x| ≤ ∑ x ∈ U, slotLoss dt |ξ false x| β η g q s := by
  induction U using Finset.induction_on generalizing f with
  | empty =>
    have ho : f = 0 := funext fun w => hz w (by simp)
    simp [ho]
  | @insert x U hx ih =>
    have ha := (mem_slots x).mp (hU (mem_insert_self x U))
    have hr := ih (Subset.trans (subset_insert x U) hU)
      (hf.vacant (mem_singleton.mpr ha)) (hp.vacant x) (vacant_unit hx he) (by
        intro w hw
        unfold Gas.vacant
        split
        · exact hz w (by rw [forall_mem_insert];exact ⟨by assumption,hw⟩)
        rfl)
    have hh := (abs_add_le _ _).trans (add_le_add
      (H.single hφ hF h₀ h₁ hf hp ha (he x (mem_insert_self x U))) hr)
    rw [sum_insert hx,sum_insert hx,← vacant_add_used x f,map_add,Pi.add_apply]
    rw [sub_add_sub_comm,add_comm (A false (used x f) [])] at hh
    exact hh

theorem Control.estimate (H : Control A σ O ξ c dt β g b q s)
    (hφ : (∑ x ∈ slots π i, |ξ true x|) ≤ β*η)
    (hF : Gas.Good σ ∅ F) (h₀ : F (blank X Mark) = 1)
    (h₁ : A true F [] = 1) (hf : Gas.Good σ {i} f)
    (hp : Charged π {i} (spinTag none) f)
    (he : ∀ u, π u = i → addAt u none f (blank X Mark) = 1) :
    |A false f [] - ∑ x ∈ slots π i, ξ false x| ≤ β * loss β b η g q s := by
  have ht := H.propagate hφ hF h₀ h₁ (slots π i) (Subset.refl _) hf hp
    (fun x hx => he x ((mem_slots x).mp hx)) (fun w hw => vacant_value hp w
      (fun x hx => hw x ((mem_slots x).mpr hx)))
  simp only [slotLoss,sum_add_distrib,← Finset.sum_mul,H.rates.slots] at ht
  have he' := H.response.field false i
  rw [← Finset.sum_mul,H.rates.slots] at he'
  have hβ : 0 ≤ β := by
    rw [← H.rates.slots i]
    exact sum_nonneg fun _ _ => H.rates.step.le
  have hη := (sum_nonneg (fun x _ => abs_nonneg (ξ true x))).trans hφ
  have hg := H.rates.coupling
  have hq := H.rates.account
  have hnn : 0 ≤ 2*(β*shift η g q s) := by
    unfold shift quiet
    rw [mul_add,← mul_assoc,mul_comm β 4,mul_assoc]
    positivity
  refine ht.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_right he' hnn)).trans_eq ?_)
  unfold loss
  ring

end Curie

end Reduction

end Kondo
