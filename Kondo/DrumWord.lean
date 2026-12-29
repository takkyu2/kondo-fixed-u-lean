module

public import Kondo.DrumFrame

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

theorem Trial.nest (h : Trial o (k+n) F b) (hb : 0 ≤ b) (ha : Derives o A 7) :
    Trial o k (F.comp (Slab.nest A n)) (b*rise 7 k n) := by
  induction n generalizing k with
  | zero =>
    rw [rise]
    simp only [Nat.ascFactorial_zero,Nat.cast_one,pow_zero,mul_one]
    exact h
  | succ n ih =>
    have hx : Trial o (k+1+n) F b := by rw [show k+1+n = k+(n+1) by omega];exact h
    have hi := (ih hx).act (mul_nonneg hb (rise_nn (by norm_num) _ _)) ha (by norm_num)
    rw [rise_step,← mul_assoc]
    exact hi

def gain (F : Op V →ₗ[ℝ] ℝ) (A B : Op V) (n : ℕ) :=
  F.comp (Slab.nest (A+B) n) - F.comp (Slab.nest A n)

theorem gain_next (F : Op V →ₗ[ℝ] ℝ) (A B : Op V) (n : ℕ) (X : Op V) :
    gain F A B (n+1) X = gain F A B n (Slab.act A X) +
      (F.comp (Slab.nest (A+B) n)) (Slab.act B X) := by
  have he : comm (A+B) X = comm A X + comm B X := by
    simp only [comm,add_mul,mul_add];abel
  simp only [gain,LinearMap.sub_apply,LinearMap.comp_apply,Slab.nest_succ,he,map_add,
    show ∀ A : Op V, Slab.act A X = comm A X from fun _ => rfl]
  abel

end Chrono

end Reduction

end Kondo
