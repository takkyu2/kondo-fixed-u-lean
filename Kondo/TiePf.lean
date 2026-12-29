module

public import Kondo.ArrivalGrid
public import Kondo.QuartCube

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Gas Kondo.Gas.Hub

namespace Tied

variable {I X : Type} {C D : I → I → ℝ} {x y u v : I} {R : List I}
  {A B : Gas.Field X → Gas.Field X → ℝ} {Z : List X} {i : X} {b c : Bool}
  {W Y : List (Gas.Field X)} {f : Obs X} {φ : X → ℝ} {dt g h r a : ℝ}

theorem cut_coincide (R : List I) (h : ∀ y ∈ R, C x y = D x y) (f : List I → ℝ) :
    Wick.cut C x R f = Wick.cut D x R f := by
  induction R generalizing f with
  | nil => rfl
  | cons y R ih =>
    rw [cut_cons,cut_cons,h y List.mem_cons_self,
      ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]

theorem pf_coincide (R : List I) (h : ∀ x ∈ R, ∀ y ∈ R, C x y = D x y) :
    pf C R = pf D R := by
  induction R using (measure (fun l : List I => l.length)).wf.induction with
  | _ R ih =>
    cases R with
    | nil => simp
    | cons x R =>
      rw [pf_cons,pf_cons,cut_coincide R (fun y hy => h _ List.mem_cons_self y
        (List.mem_cons_of_mem x hy))]
      apply cut_sublist
      intro w hw hl
      exact ih w (by change w.length < R.length+1;omega) (fun i hi j hj =>
        h _ (List.mem_cons_of_mem x (hw.subset hi)) _ (List.mem_cons_of_mem x (hw.subset hj)))

/-- A single diagonal contact term in the contraction of one spin species. -/
def contact (u v : I) (C : I → I → ℝ) (x y : I) :=
  C x y - (if x = u ∧ y = v then 1/2 else 0) + (if x = v ∧ y = u then 1/2 else 0)

theorem contact_flip (h : ∀ i j, C j i = -C i j) (u v x y : I) :
    contact u v C y x = -contact u v C x y := by
  rw [contact,contact,h x y]
  simp only [and_comm]
  ring

theorem pf_avoid (h : u ∉ R ∨ v ∉ R) : pf (contact u v C) R = pf C R := by
  apply pf_coincide
  intro i hi j hj
  rw [contact,ite_eq_right (by rintro ⟨rfl,rfl⟩;tauto),
    ite_eq_right (by rintro ⟨rfl,rfl⟩;tauto),sub_zero,add_zero]

end Tied

end Reduction

end Kondo
