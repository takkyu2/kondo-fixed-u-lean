module

public import Kondo.StepCosts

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

variable {l : Pick V n} {ω : Op V →ₗ[ℝ] ℝ}

variable {a p d : ℝ} {C : Gas.Field (Slot V n) → Gas.Field (Slot V n) → ℝ}
  {W : List (Gas.Field (Slot V n))} {f : Obs (Slot V n)}

variable (z : Lab V)

theorem back_diff {I : Type} {X Y : I → Op V} {e : I → ℝ} (hp : 1 ≤ p)
    (hx : ∀ i, Cap (X i) p) (hy : ∀ i, Cap (Y i) p)
    (he : ∀ i, Cap (X i - Y i) (e i)) (L : List I) :
    Cap (backwards X L - backwards Y L) (p^L.length * (L.map e).sum) := by
  have hp' := zero_le_one.trans hp
  induction L with
  | nil =>
    simp only [backwards,List.reverse_nil,List.map_nil,List.prod_nil,sub_self,List.sum_nil,mul_zero]
    exact Cap.zero
  | cons i L ih =>
    have hm := back_const (D := Y) (Z := L) fun j _ => hy j
    have h := (ih.mul (hx i)).add (hm.mul (he i))
    rw [backwards_cons,backwards_cons,List.length_cons,pow_succ,List.map_cons,List.sum_cons,
      show backwards X L * X i - backwards Y L * Y i =
        (backwards X L - backwards Y L)*X i + backwards Y L*(X i - Y i)
        by rw [sub_mul,mul_sub]; abel]
    apply h.mono
    linarith only [mul_le_mul_of_nonneg_right hp
      (mul_nonneg (pow_nonneg hp' L.length) (he i).1)]

end Chrono

end Reduction

end Kondo
