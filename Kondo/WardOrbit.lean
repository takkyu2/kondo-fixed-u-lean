module

public import Kondo.WardStep
public import Kondo.WardOperations

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick

variable {I M D : Type} {C U d : I → I → ℝ} {V J P Q R : I → Poly I M}
  {G : Input I M} {X Y : Poly I M} {q p dt a b : ℝ} {i j : I} {m : List M}
  {A B L : List I} {k u : Key I M}
variable {e f : Warp I M}
variable [Fintype I] [Fintype M]

namespace Warp

abbrev Grouping (C U d : I → I → ℝ) (V : I → Poly I M) :=
  {e : Warp I M // e.Fits C U d V}

instance (C U d : I → I → ℝ) (V : I → Poly I M) : Nonempty (Grouping C U d V) :=
  ⟨⟨_,Fits.unit _ _ _ _⟩⟩

def slot (C U d : I → I → ℝ) (V : I → Poly I M) :=
  (Fintype.card (Grouping C U d V) : ℝ)⁻¹

def average (C U d : I → I → ℝ) (V P : I → Poly I M) :=
  slot C U d V • ∑ e : Grouping C U d V, e.val.act P

theorem slot_pos (C U d : I → I → ℝ) (V : I → Poly I M) : 0 < slot C U d V := by
  have hh := Fintype.card_pos (α:=Grouping C U d V)
  unfold slot
  positivity

theorem average_const (C U d : I → I → ℝ) (V : I → Poly I M) (b : ℝ) :
    slot C U d V * (∑ _ : Grouping C U d V, b) = b := by
  have hh := Fintype.card_pos (α:=Grouping C U d V)
  simp only [sum_const,card_univ,nsmul_eq_mul,slot]
  exact inv_mul_cancel_left₀ (by positivity) b

theorem Fits.average (he : e.Fits C U d V) (P : I → Poly I M) :
    e.act (Warp.average C U d V P) = Warp.average C U d V P := by
  let f : Grouping C U d V → Grouping C U d V :=
    fun x => ⟨x.val.next e,x.property.next he⟩
  have hi : Function.Injective f := fun x y h =>
    Subtype.ext (next_injective e (congrArg Subtype.val h))
  let F := Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩
  rw [Warp.average,act_smul,act_sum]
  apply congrArg (slot C U d V • ·)
  have ht := Equiv.sum_comp F (fun x => x.val.act P)
  refine Eq.trans ?_ ht
  exact sum_congr rfl (fun x _ => (act_next x.val e P).symm)

theorem average_odd (C U d : I → I → ℝ) (V : I → Poly I M) (ho : ∀ i, InSector 1 (P i))
    (i : I) : InSector 1 (average C U d V P i) := by
  rw [average,Pi.smul_apply,Finset.sum_apply]
  exact .smul (.sum _ _ (fun x _ => x.val.odd ho i)) _

end Warp

end Reduction

end Kondo
