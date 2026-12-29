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

variable [Fintype I] [Fintype M]

/-- Linearity includes the boundary data, which may be arbitrary functions
of the list of external legs and of the spectator insertions. -/
theorem Step.map {F : L → Input I M} (h : ∀ l, Step C U J (F l))
    (R : (L → ℝ) →ₗ[ℝ] ℝ) : Step C U J (fun u A => R (fun l => F l u A)) := by
  constructor
  · intro u A B W
    rw [← smul_eq_mul,← map_smul]
    apply congrArg R
    exact funext fun l => (h l).skew u A B W
  · intro u A hn
    by_contra hh
    have hz : (fun l => F l u A) = 0 := funext fun l =>
      Classical.byContradiction fun hu => hh ((h l).finite u A hu)
    exact hn (by rw [hz,map_zero])
  intro u i
  funext A
  have he : (fun l => F l u (i::A)) - cut C i A (fun B l => F l u B) =
      (∑ j, ((-1:ℝ)^u.2.length * U i j) • (fun l => F l (tailKey j u) A)) +
      ∑ k ∈ (J i).support, J i k • (fun l => F l (markKey k u) (k.2++A)) := by
    funext l
    have he := congrFun ((h l).root u i) A
    have hh := map_cut (LinearMap.proj l) C i A (fun B l => F l u B)
    simp only [LinearMap.proj_apply] at hh
    simp only [remainder,tailTest,layerTest,Pi.add_apply,Finset.sum_apply,Pi.smul_apply] at he
    simp only [Pi.sub_apply,hh,Pi.add_apply,Finset.sum_apply,Pi.smul_apply]
    exact he
  have ht := congrArg R he
  simp only [map_sub,map_cut,map_sum,map_add,map_smul] at ht
  simp only [remainder,tailTest,layerTest,Pi.add_apply,Finset.sum_apply,Pi.smul_apply]
  exact ht

end Reduction

end Kondo
