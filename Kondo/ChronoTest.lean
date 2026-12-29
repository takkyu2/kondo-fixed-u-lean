module

public import Kondo.ChronoEvents

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Chrono

open Kondo.Gas Kondo.Gas.Hub Kondo.Reduction.Tied

variable {V X : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {A B D S Y : Op V} {T g u dt : ℝ} {η : V → ℝ}
  {π : X → V} {τ : X → ℝ} {F : X → X → ℝ} {i : X}
  {W U : List (Gas.Field X)} {Z : List X} {f : Obs X}

open Event

variable {l : List (Event X V)} {ω : Op V →ₗ[ℝ] ℝ}
  {C : Gas.Field X → Gas.Field X → ℝ}

theorem change_config (l : List (Event X V)) (π : X → V)
    {b c : Gas.Config X Mark} (h : ∀ x ∈ slotsOf l, b x = c x) :
    backwards (update π b) l = backwards (update π c) l := by
  apply congrArg List.prod
  apply List.map_congr_left
  intro p hp
  rcases p with i|D|e
  · have hi : i ∈ slotsOf l :=
      List.mem_filterMap.mpr ⟨bulk i,List.mem_reverse.mp hp,rfl⟩
    simp [update,particle,h i hi]
  · rfl
  rfl

theorem observe_step (hi : i ∉ slotsOf l) :
    let R := expand id (slotsOf l) dt g u 0 C
    R (observe ω π (bulk i::l) S) = R (observe ω π l S) ∧
    ∀ m, R (addAt i m (observe ω π (bulk i::l) S)) =
      R (observe ω π l (atSite (π i) (pauli (spinTag m))*S)) := by
  have he {p q} (h : ∀ b, restricts (slotsOf l) b → p b = q b) :
      expand id (slotsOf l) dt g u 0 C p = expand id (slotsOf l) dt g u 0 C q := by
    simp only [expand,LinearMap.comp_apply,Data.agree _ _ h]
  refine ⟨he ?_,fun m => he ?_⟩
  · intro b hb
    simp [observe,backwards_cons,update,particle,hb i hi]
  intro b hb
  rw [addAt_apply,ite_eq_left (hb i hi),observe,observe,backwards_cons,
    change_config l π (c:=b) (fun x hx =>
      Function.update_of_ne (show x ≠ i from fun h => hi (h ▸ hx)) _ _)]
  simp [update,particle,mul_assoc]

theorem observe_head (p : Event X V) (hp : ∀ b, update π b p = D) :
    observe ω π (p::l) S = observe ω π l (D*S) := by
  funext b
  rw [observe,observe,backwards_cons,hp,mul_assoc]

end Chrono

end Reduction

end Kondo
