module

public import Kondo.InletPlain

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

theorem Control.reset (H : Control A σ O ξ c dt β g b q s)
    (hφ : (∑ x ∈ slots π i, |ξ true x|) ≤ β*η)
    (hF : Gas.Good σ ∅ F) (h₀ : F (blank X Mark) = 1)
    (h₁ : A true F [] = 1) (hf : Gas.Good σ {i} f) :
    |A true f [] - f (blank X Mark)| ≤ 2 * (β * shift η g q s) := by
  have he : centered (A true) F = 0 := by rw [centered_apply,h₁,h₀,sub_self]
  have hh : centered (A true) (resetSite σ i f) = 0 := by
    have hr : Gas.Good σ ∅ (resetSite σ i f) := by simpa using hf.resetSite i
    rw [empty_uniq hr hF h₀,map_smul,he,smul_zero]
  have ht := remove_slots hf (mem_singleton_self i) (fun _ => True) trivial (fun _ _ _ => trivial)
    (centered (A true)) (fun x => |ξ true x| * 4 + dt*(3*g*quiet q s)) (fun x hx f hf _ => by
      rw [centered_used]; exact H.full hf hx)
  rw [hh,abs_zero,zero_add,sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,H.rates.slots] at ht
  unfold shift
  change |A true f [] - f (blank X Mark)| ≤ _ at ht
  linarith only [ht,hφ]

end Curie

end Reduction

end Kondo
