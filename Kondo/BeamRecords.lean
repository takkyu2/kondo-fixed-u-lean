module

public import Kondo.BeamSpace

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

open Kondo.Gas Kondo.Gas.Hub

variable {V : Type} [Fintype V] {o : V → ℕ} {n : ℕ} {k : Fin n}
  {l : Pick V n} {M : Set (Fin n)} {s : Finset (Fin n)} {L : List (Fin n)}
  {p w : Fin n → V → ℝ} {q : Fin n → Bool × Bool} {v : V → ℝ} {a b : ℝ}

variable {U : List (Beam V n)} {r : ℕ} (z : Lab V)

omit [Fintype V] in
theorem beam_perm (hu : (U.map Prod.fst).Nodup) :
    (U.map Prod.fst).Perm (times (instruments U)) := by
  apply (List.perm_ext_iff_of_nodup hu (times_distinct _)).mpr
  intro i
  simp [instruments]

omit [Fintype V] in
theorem beam_card (hu : (U.map Prod.fst).Nodup) :
    (instruments U).card = U.length := by
  rw [instruments,List.toFinset_card_of_nodup hu,List.length_map]

theorem enc_perm (hu : (U.map Prod.fst).Nodup)
    (hp : ∀ i ∈ U, q i.1 = i.2.1 ∧ p i.1 = i.2.2) :
    (U.map enc).Perm (rays (instruments U) q p) := by
  have h := (beam_perm hu).map (fun k => ray k (q k) (p k))
  rw [List.map_map] at h
  have he : U.map enc = U.map ((fun k => ray k (q k) (p k)) ∘ Prod.fst) := by
    apply List.map_congr_left
    intro i hi
    simp only [enc,Function.comp_apply,(hp i hi).1,(hp i hi).2]
  rw [he]
  exact h

omit [Fintype V] in
theorem beam_prod (hu : (U.map Prod.fst).Nodup)
    (hp : ∀ i ∈ U, q i.1 = i.2.1 ∧ p i.1 = i.2.2) (f : (V → ℝ) → ℝ) :
    ∏ k ∈ instruments U, f (p k) = (U.map (fun i => f i.2.2)).prod := by
  rw [instruments,List.prod_toFinset _ hu,List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i hi => congrArg f (hp i hi).2)

end Chrono

end Reduction

end Kondo
