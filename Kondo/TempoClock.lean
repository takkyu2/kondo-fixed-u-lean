module

public import Kondo.TempoFree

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

open Kondo.Gas Kondo.Gas.Hub Kondo.Reduction.Tied Event

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {A B S Y : Op V} {T g u dt : ℝ} {n : ℕ} {k : Fin n}
  {R : Fin n → Option (Gas.Field V)} {D : Fin n → Op V} {M : Set (Fin n)}
  {E : Levels (oneBody J)} {L : List (Fin n)} {b : Gas.Config (Slot V n) Mark}

theorem timeline (A : Op V) (dt : ℝ) (D : Fin n → Op V) :
    exp ((-((n:ℝ)*dt)) • A) *
        backwards (fun i => Slab.motion A (D i) ((i.val:ℝ)*dt)) (List.finRange n) =
      backwards (fun i => exp ((-dt) • A) * D i) (List.finRange n) := by
  induction n with
  | zero => simp [backwards]
  | succ n ih =>
    have he : exp ((-((↑(n+1):ℝ)*dt)) • A) * exp (((n:ℝ)*dt) • A) =
        exp ((-dt) • A) := by
      rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left _).smul_right _),
        ← add_smul,Nat.cast_succ,show -(((n:ℝ)+1)*dt)+(n:ℝ)*dt = -dt by ring]
    rw [List.finRange_succ_last,backwards_append,backwards_append,backwards_cons,backwards_cons,
      backwards_map,backwards_map]
    simp only [Fin.val_last,Fin.val_castSucc,show ∀ F : Fin (n+1) → Op V, backwards F [] = 1
      from fun _ => rfl,one_mul]
    rw [Slab.motion,← mul_assoc,← mul_assoc,← mul_assoc,he,mul_assoc (exp ((-dt) • A) * _),
      ih (fun i => D i.castSucc)]

def runTime (A : Op V) (dt : ℝ) (F : Fin n → Op V) :=
  backwards (fun i => exp ((-dt) • A) * F i) (List.finRange n)

theorem thermal_line (ht : 0 < n) (D : Fin n → Op V) (A S : Op V) (T : ℝ) :
    gibbs A T false
      (backwards (fun i => Slab.motion A (D i) ((i.val:ℝ)*rowStep T n)) (List.finRange n) * S) =
      trace (runTime A (rowStep T n) D * S) / trace (heat A T) := by
  have hx := timeline A (rowStep T n) D
  rw [step_exact T ht,← neg_div] at hx
  simp only [runTime,gibbs,partitionQ,LinearMap.coe_mk,AddHom.coe_mk,
    selectQ,Bool.false_eq_true,↓reduceIte,one_mul,mul_one,heat,← mul_assoc,hx]

end Chrono

end Reduction

end Kondo
