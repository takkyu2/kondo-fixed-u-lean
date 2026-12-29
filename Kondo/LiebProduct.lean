module

public import Kondo.LiebRipple

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Lieb

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y : Op V} {g u T a b t p q d : ℝ}

theorem bracket_mul (p q : ℝ) (X Y Z : Op V) :
    bracket (p*q) (X*Y) Z = X * bracket q Y Z + q • (bracket p X Z * Y) := by
  simp only [bracket,Matrix.mul_sub,Matrix.sub_mul,mul_smul_comm,smul_mul_assoc,
    Matrix.mul_assoc,smul_sub,smul_smul,mul_comm q p]
  abel

theorem Ripple.product (hx : Ripple o p X d) (hy : Ripple o q Y d) (hq : |q| = 1)
    (ha : Cap X a) (hb : Cap Y a) : Ripple o (p*q) (X*Y) (2*a*d) := by
  intro φ b h0 hf
  let L (i : V × Bool) := (φ i).comp (LinearMap.mulLeft ℝ X)
  let R (i : V × Bool) := (φ i).comp (LinearMap.mulRight ℝ Y)
  have he : detect o (p*q) φ (X*Y) =
      detect o q L Y + q * detect o p R X := by
    simp only [detect_eq,bracket_mul,map_add,map_smul,smul_eq_mul,L,R,
      LinearMap.comp_apply,LinearMap.mulLeft_apply,LinearMap.mulRight_apply,Finset.mul_sum,
      Finset.sum_add_distrib]
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,hq,one_mul]
  have hn := mul_nonneg h0 ha.1
  exact (add_le_add (hy L _ hn (fun i => Test.left (hf i) ha))
    (hx R _ hn (fun i => Test.right (hf i) hb))).trans_eq (by ring)

theorem rough (ho : Function.Injective o) (hp : |p| = 1) (hx : Cap X a)
    (S : Finset V) (hs : ∀ i ∉ S, ∀ s, bracket p X (leg o (i,s)) = 0) :
    Ripple o p X (4*a*S.card) := by
  intro φ q hq hf
  have hi (i : V × Bool) : |φ i (bracket p X (leg o i))| ≤ q*(2*a) := by
    refine hf i (((hx.mul (unit_leg ho i)).sub (((unit_leg ho i).mul hx).scale p)).mono ?_)
    rw [hp]
    exact le_of_eq (by ring)
  rw [detect_eq,Fintype.sum_prod_type]
  rw [← sum_subset (subset_univ S) (by
    intro i _ h
    simp [hs i h])]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ S, ∑ _s : Bool, q*(2*a) :=
      sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => hi (i,s))
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul]; push_cast; ring

def Local (o : V → ℕ) (p : ℝ) (X : Op V) :=
  |p| = 1 ∧ Cap X 2 ∧ ∃ S : Finset V, S.card ≤ 2 ∧ Confined o S X ∧
    ∀ i ∉ S, ∀ s, bracket p X (leg o (i,s)) = 0

theorem Local.initial (ho : Function.Injective o) (h : Local o p X) : Ripple o p X 16 := by
  obtain ⟨hp,hc,S,hs,_,he⟩ := h
  refine (rough ho hp hc S he).mono ?_
  have : (S.card:ℝ) ≤ 2 := by exact_mod_cast hs
  linarith

theorem local_leg (ho : Function.Injective o) (i : V × Bool) : Local o (-1) (leg o i) := by
  refine ⟨by norm_num, (unit_leg ho i).mono (by norm_num), {i.1}, by simp,
    Confined.field _ _ _, fun j _ s => ?_⟩
  simp only [bracket,leg,neg_one_smul,sub_neg_eq_add,car o ho]

end Lieb

end Kondo
