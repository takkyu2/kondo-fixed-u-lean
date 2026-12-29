module

public import Kondo.RetreatMap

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

variable {I M L : Type} [Fintype I] [Fintype M] {F R D K U C H : I → I → ℝ}
  {B : L → L → ℝ} {T : I → L} {W : Weight I M} {X Y : List I}
  {m : List M} {P Q V : I → Poly I M} {A Z : Poly I M}
  {dt s t q δ g u a b : ℝ} {G : List M → List I → ℝ}

theorem shift_cost (h : Effective W dt F R K V) (hd : Division K D C U)
    (he : Exact C U (joined dt C V) (Finsupp.single ([],X) 1) Z)
    (m : List M) :
    unfoldWeight W F R K id m X =
      evalF Z (insertions (unfoldWeight W F (mult R U) D id) id m []) := by
  have hb : Reproduces D id D := ⟨hd.flip,fun _ _ => rfl⟩
  have hr := hd.incl h.flip hb
  have hs := lift_split h.flip hb hd.rule
  have hu := he.insert (h.law hr) hs h.odd m []
  rw [hs.lift,evalF_single,one_mul] at hu
  simp only [insertions,List.map_nil,List.nil_append,List.append_nil] at hu
  exact (narrow hr W F R m X).symm.trans hu.symm

theorem shift_word (h : Effective W dt F R K V) (hd : Division K D C U)
    (hr : Solved dt C U H q δ s V P Q) (he : X.length % 2 = 0) :
    ∃ Z : Poly I M, InSector 0 Z ∧
      budgetF Z (unitCost (q*s) (lowPrice s)) ≤ highPrice s ^ X.length ∧
      ∀ m, unfoldWeight W F R K id m X =
        evalF Z (insertions (unfoldWeight W F (mult R U) D id) id m []) := by
  have hx : InSector 0 (Finsupp.single (([],X):Key I M) (1:ℝ)) := by
    intro k hk
    rw [Finsupp.support_single _ one_ne_zero,mem_singleton] at hk
    subst k
    exact he
  obtain ⟨Z,hz,hu,hb⟩ := hr.insertion hx
  refine ⟨Z,hz,?_,shift_cost h hd hu⟩
  simpa only [budgetF_single,abs_one,one_mul,unitCost,List.length_nil,pow_zero]
    using hb

end Chrono

end Reduction

end Kondo
