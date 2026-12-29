module

public import Kondo.InletScale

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

variable {s g q T κ : ℝ}

set_option exponentiation.threshold 650

/-- Temperature and error constant for the site and pressure expansions. -/
def Accuracy (g T κ : ℝ) :=
  (g ≤ 1/2^128 ∧ 2^59*g^2 ≤ T ∧ κ = 2^59) ∨
  (2^82*g^2 ≤ T ∧ κ = 2^67)

theorem edge (hl : g ≤ 1/2^128) (ht : 2^59*g^2 ≤ T) :
    Accuracy g T (2^59) := Or.inl ⟨hl,ht,rfl⟩

theorem hot (ht : 2^82*g^2 ≤ T) : Accuracy g T (2^67) := Or.inr ⟨ht,rfl⟩

theorem Accuracy.warm (h : Accuracy g T κ) : GridWarm g T := by
  rcases h with ⟨hg,ht,_⟩|⟨ht,_⟩
  · exact Or.inl ⟨hg,ht⟩
  exact Or.inr ht

theorem Accuracy.pos (h : Accuracy g T κ) : 0 < κ := by
  rcases h with ⟨_,_,rfl⟩|⟨_,rfl⟩ <;> positivity

theorem Accuracy.cost (h : Accuracy g T κ) (hg : 0 < g)
    (hq : 0 < q) (he : g*q = 1/2^30) (ha : spinScale q s ≤ 2^46*g) (hb : s ≤ 2^50*g) :
    coefficient q s ≤ κ/50*g := by
  rcases h with ⟨hl,_,rfl⟩|⟨_,rfl⟩
  · have hs : s ≤ 1/2^76 := by linarith only [hl,hb]
    have hd : 2^22/q = 2^52*g := by
      rw [div_eq_iff hq.ne']
      linarith only [he]
    rw [coefficient,hd]
    linarith only [spinScale_floor hq he hs hb,hg]
  exact (coefficient_cap hq ha he).trans (by linarith only [hg])

end Curie

end Reduction

end Kondo
