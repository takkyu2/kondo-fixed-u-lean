module

public import Kondo.RateMove

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick

variable {I M L D : Type} {d : I → I → ℝ} {f g : I → ℝ}
  {a b c h p q r s t u v : ℝ} {m : List M} {i j : I}
  {C U H : I → I → ℝ} {J V P Q R N : I → Poly I M} {G : Input I M}
  {dt : ℝ} {X Y : Poly I M} {k : Key I M}

variable [Fintype I] [Fintype M]

def clip (X : Poly I M) : Poly I M := X.filter (· ∈ restricted I M)

theorem clip_cost (X : Poly I M) {w : Key I M → ℝ} (hw : ∀ i, 0 ≤ w i) :
    budgetF (clip X) w ≤ budgetF X w := budgetF_part _ _ hw

theorem Step.clip (h : Step C U J G) (X : Poly I M) :
    evalF (Reduction.clip X) (boundary G) = evalF X (boundary G) := by
  rw [Reduction.clip,evalF_filter]
  apply Finsupp.sum_congr
  intro i _
  dsimp only
  split
  · rfl
  next hi => rw [boundary,h.long hi]

abbrev Chest (I M : Type) [Fintype I] [Fintype M] :=
  ↥(Finsupp.supported ℝ ℝ (restricted I M))

def trim (P : I → Poly I M) : I → Chest I M :=
  fun i => Finsupp.restrictDom ℝ ℝ (restricted I M) (P i)

def unpack (B : I → Chest I M) : I → Poly I M := fun i => (B i).val

theorem trim_eq (P : I → Poly I M) : unpack (trim P) = fun i => clip (P i) := rfl

theorem solve_end {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (F : E →ₗ[ℝ] E) (h : ∀ x, x = F x → x = 0) (b : E) : ∃ x, x = b + F x := by
  let B : E →ₗ[ℝ] E := LinearMap.id - F
  have hi : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro X hx
    exact h X (sub_eq_zero.mp hx)
  obtain ⟨X,hX⟩ := (LinearMap.injective_iff_surjective.mp hi) b
  exact ⟨X,sub_eq_iff_eq_add.mp hX⟩

theorem finite_implicit (A : (I → Poly I M) →ₗ[ℝ] (I → Poly I M))
    (hz : ∀ X : I → Poly I M, X = (fun i => clip (A X i)) → X = 0)
    (P : I → Poly I M) :
    ∃ X : I → Poly I M, X = fun i => clip (P i + A X i) := by
  let e : Chest I M ≃ₗ[ℝ] (↥(restricted I M) →₀ ℝ) := Finsupp.supportedEquivFinsupp _
  let _ : FiniteDimensional ℝ (Chest I M) :=
    Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  let F : (I → Chest I M) →ₗ[ℝ] (I → Chest I M) := {
    toFun := fun B => trim (A (unpack B))
    map_add' := by
      intro X Y
      rw [show unpack (X+Y) = unpack X + unpack Y by rfl,map_add]
      funext i
      exact map_add (Finsupp.restrictDom ℝ ℝ (restricted I M)) _ _
    map_smul' := by
      intro c X
      rw [show unpack (c • X) = c • unpack X by rfl,map_smul]
      funext i
      exact map_smul (Finsupp.restrictDom ℝ ℝ (restricted I M)) c _ }
  have hi : ∀ X, X = F X → X = 0 := by
    intro X he
    have h0 := hz (unpack X) (congrArg unpack he)
    funext i
    exact Subtype.ext (congrFun h0 i)
  obtain ⟨B,he⟩ := solve_end F hi (trim P)
  refine ⟨unpack B,?_⟩
  funext i
  rw [clip,Finsupp.filter_add]
  exact congrFun (congrArg unpack he) i

end Reduction

end Kondo
