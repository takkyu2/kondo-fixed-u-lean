module

public import Kondo.BellCenter

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bell

open Choi Fold Sectors SpinSign

variable {V S : Type} [Fintype V] [Fintype S] [DecidableEq S]
  {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u T x a d : ℝ}

def exchangePart (o : V → ℕ) (g : ℝ) :=
  ∑ i, (g/2) • jump (Fold.flip i) (fun s => swapAt o s i ⊗ₖ swapAt o s i)

theorem drift_sub (D : Bits V → Mat V) (R : Mat V) :
    onDiag (fun s => drift (D s - R) (D s - R)) =
      onDiag (fun s => drift (D s) (D s)) - onDiag (fun _ => drift R R) := by
  ext ⟨s,x,y⟩ ⟨t,v,w⟩
  by_cases h : s = t
  · subst t
    simp only [onDiag,of_apply,↓reduceIte,drift,Matrix.add_apply,Matrix.sub_apply,kroneckerMap_apply]
    ring
  simp [onDiag,h]

theorem centered_iso [Nonempty V] (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (g u : ℝ) :
    let D (s : Bits V) := Fold.side o J g u s - slope V u
    iso (Sectors.relabel o hp.1) (H o J g u - rebate V u) =
      onDiag (fun s => drift (D s) (D s)) - (channel u centered + exchangePart o g) := by
  rw [map_sub,iso_H ho hj hp,rebate,split_iso]
  dsimp only
  rw [drift_sub]
  change _ - (channel u Fold.occ + exchangePart o g) - _ = _
  rw [sub_sub,add_right_comm (channel u Fold.occ),reassign]
  abel

theorem thermal [Nonempty V] (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) :
    Preserves (iso (Sectors.relabel o hp.1) (heat (H o J g u - rebate V u) T)) := by
  have hp' : Preserves (channel u centered + exchangePart o g) :=
    Preserves.add (Preserves.sum fun i : V =>
      jump_pos (id : Bits V → Bits V) (fun _ => centered i) hu)
      (Preserves.sum fun i : V =>
        jump_pos (Fold.flip i) (fun s => swapAt o s i) (show 0 ≤ g/2 by positivity))
  rw [heat,iso_exp,map_smul,centered_iso ho hj hp,smul_sub,SpinSign.diag_smul,neg_div,
    neg_smul (1/T) (channel u centered + exchangePart o g),sub_neg_eq_add,add_comm]
  exact with_drift (hp'.scale (by positivity)) _

end Bell

end Kondo
