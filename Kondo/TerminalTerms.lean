module

public import Kondo.TerminalCouple

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {I M : Type} {dt q s δ r T b a : ℝ}
  {C : I → I → ℝ} {V : I → Poly I M} {G : List M → List I → ℝ}
  {W : I → Wire I M} {d : I → I → ℝ} {m : List M} {Y : List I}
  {i : I} {F : ℝ → Matrix I I ℝ} {B A : Matrix I I ℝ}

def leftover (V : I → Poly I M) (i : I) :=
  rest V i + embedWire (taggedW (cables V) i)

variable [Fintype I]

theorem plain_eval (W : I → Wire I M) (f : Link I M → ℝ) (i : I) :
    evalF (plainW W i) f = ∑ j, unmarked W i j * f ([],j) := by
  let e : I ↪ Link I M := ⟨fun j => ([],j),by intro x y; simp⟩
  have hs : (plainW W i).support ⊆ univ.map e := by
    intro k hk
    have hu : k.1 = [] := by
      by_contra hn
      apply Finsupp.mem_support_iff.mp hk
      rw [plainW,restrict_at]
      exact ite_eq_right hn
    exact mem_map.mpr ⟨k.2,mem_univ _,by simp [e,← hu]⟩
  unfold evalF
  rw [Finsupp.sum_of_support_subset _ hs _ (by simp),sum_map]
  apply sum_congr rfl
  intro j _
  change plainW W i ([],j) * f ([],j) = _
  rw [plainW,restrict_at,ite_eq_left rfl]
  rfl

theorem split_eval (V : I → Poly I M) (f : Key I M → ℝ) (i : I) :
    evalF (V i) f = evalF (leftover V i) f +
      (unmarked (cables V) *ᵥ fun j => f ([],[j])) i := by
  conv_lhs => rw [unpack_wire V i,evalF_add,embed_eval]
  have he : wires (V i) = plainW (cables V) i + taggedW (cables V) i :=
    (congrFun (wire_parts (cables V)) i).symm
  rw [he,evalF_add,plain_eval,leftover,evalF_add,embed_eval]
  change _ = _ + ∑ j, unmarked (cables V) i j * f ([],[j])
  ring

theorem multiplied_cut (A : Matrix I I ℝ) (C : I → I → ℝ) (f : List I → ℝ)
    (Y : List I) (i : I) :
    (A *ᵥ fun j => Wick.cut C j Y f) i = Wick.cut (fun i j => (A*Matrix.of C) i j) i Y f := by
  induction Y generalizing f with
  | nil => simp [mulVec,dotProduct]
  | cons j Y ih =>
    rw [cut_cons,← ih]
    simp only [mulVec,dotProduct,cut_cons,smul_eq_mul,mul_sub,sum_sub_distrib,
      Matrix.mul_apply,Matrix.of_apply,Finset.sum_mul,mul_assoc]

end Reduction

end Kondo
