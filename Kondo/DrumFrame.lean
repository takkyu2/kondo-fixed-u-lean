module

public import Kondo.DrumTest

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

open Slab

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y S : Op V} {a b p q r T g u : ℝ} {i j : V} {d t : Bool}
  {k n : ℕ} {F ω : Op V →ₗ[ℝ] ℝ} {x : Gas.Field V} {W U : List (Gas.Field V)}

theorem Trial.frame (h : Trial o (k+1) F b) (hb : 0 ≤ b) (ha : Derives o A p)
    (W U : List (Gas.Field V)) (he : (U.length+W.length)%2 = 1)
    (hl : U.length+W.length ≤ 2*k) :
    |F (letters o U * comm A (letters o W))| ≤
      W.length * (p*(b*512^(U.length+W.length))) := by
  induction W generalizing U with
  | nil =>
    change |F (letters o U * comm A 1)| ≤ _
    simp [comm]
  | cons x W ih =>
    rw [List.length_cons] at he hl
    have hf := h.triple (U := U) (W := W) (by omega) (by omega)
    have ht := ha _ _ (by positivity) hf x
    have hi := ih (U ++ [x]) (by simp;omega) (by simp;omega)
    rw [letters_append,letters_one,List.length_append,List.length_singleton] at hi
    rw [letters_cons,comm_right,mul_add,← mul_assoc,← mul_assoc,map_add]
    refine (abs_add_le _ _).trans ((add_le_add ht hi).trans_eq ?_)
    rw [List.length_cons,show U.length+(W.length+1) = U.length+1+W.length by omega]
    push_cast
    ring

theorem Trial.act (h : Trial o (k+1) F b) (hb : 0 ≤ b) (ha : Derives o A p)
    (hp : 0 ≤ p) : Trial o k (F.comp (Slab.act A)) (b*(2*p*k)) := by
  intro W he hl
  have hf := h.frame hb ha W [] (by simpa) (by simpa)
  change |F (1 * comm A (letters o W))| ≤ _ at hf
  rw [one_mul,List.length_nil,zero_add] at hf
  refine hf.trans ?_
  calc
    _ ≤ (2*k:ℝ) * (p*(b*512^W.length)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (by positivity)
    _ = _ := by ring

end Chrono

end Reduction

end Kondo
