module

public import Kondo.WardMatch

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

namespace Warp

def link (e : Warp I M) : Equiv.Perm (Link I M) :=
  Equiv.prodCongr (Equiv.listEquivOfEquiv e.marks) e.fields

theorem link_apply (e : Warp I M) (k : Link I M) :
    e.link k = (k.1.map e.marks,e.fields k.2) := rfl

theorem link_at (e : Warp I M) (P : I → Poly I M) (i : I) (k : Link I M) :
    cables (e.act P) (e.fields i) (e.link k) =
      e.root i * (signs e.tag k.1 * e.field k.2 * cables P i k) := by
  change e.act P (e.fields i) (e.key (k.1,[k.2])) = _
  rw [act_at]
  rcases k with ⟨m,j⟩
  simp [phase,cables,wires_at,signs]

theorem link_eval (e : Warp I M) (P : I → Poly I M) (i : I) (f : Link I M → ℝ) :
    evalF (cables (e.act P) (e.fields i)) f =
      e.root i * evalF (cables P i)
        (fun k => signs e.tag k.1 * e.field k.2 * f (e.link k)) := by
  rw [cables,wires_eval,act_eval,cables,wires_eval]
  congr 1
  apply evalF_same
  rintro ⟨m,_|⟨a,_|⟨b,L⟩⟩⟩ _ <;> simp [twist,phase,key_apply,link_apply]

theorem link_budget (e : Warp I M) (P : I → Poly I M) (i : I) (f : Link I M → ℝ) :
    budgetF (cables (e.act P) (e.fields i)) f =
      budgetF (cables P i) (fun k => f (e.link k)) := by
  have hs : (cables (e.act P) (e.fields i)).support ⊆ (cables P i).support.map
      e.link.toEmbedding := by
    intro k hk
    obtain ⟨x,rfl⟩ := e.link.surjective k
    refine mem_map.mpr ⟨x,Finsupp.mem_support_iff.mpr ?_,rfl⟩
    intro he
    exact Finsupp.mem_support_iff.mp hk (by rw [link_at,he,mul_zero,mul_zero])
  rw [budgetF,Finsupp.sum_of_support_subset _ hs _ (by simp),sum_map]
  simp only [Equiv.coe_toEmbedding,link_at,abs_mul,root_abs,abs_eq_one (signs_square e.tag_square _),
    abs_eq_one (e.field_square _),one_mul]
  rfl

theorem bare_at (h : e.act P = P) (i j : I) :
    unmarked (cables P) (e.fields i) (e.fields j) =
      e.parity * e.field i * e.field j * unmarked (cables P) i j := by
  have he := e.link_at P i ([],j)
  rw [h,signs_nil,one_mul,← mul_assoc] at he
  exact he

end Warp

end Reduction

end Kondo
