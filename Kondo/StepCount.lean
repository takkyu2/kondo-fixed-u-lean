module

public import Kondo.StepProduct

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

def Lab.charge (M : Set (Fin n)) (k : Fin n) :=
  z.dt n * (z.cheap n + if k ∈ M then z.rare n else 0)

def Lab.global (n r : ℕ) := (1/z.T)*z.cheap n + z.dt n*r*z.rare n

theorem Lab.global_nn (hn : 0 < n) (r : ℕ) : 0 ≤ z.global n r :=
  add_nonneg (mul_nonneg (one_div_nonneg.mpr z.temp.le) (z.cheap_nn n))
    (mul_nonneg (mul_nonneg (z.pos hn).le (Nat.cast_nonneg _)) (z.rare_nn n))

theorem Lab.total (hn : 0 < n) {r : ℕ} (h : M.toFinset.card ≤ r) :
    ((List.finRange n).map (z.charge M)).sum ≤ z.global n r := by
  have ha : (List.finRange n).toFinset = univ := by ext i; simp
  have hb : univ.filter (· ∈ M) = M.toFinset := by ext i; simp
  rw [← List.sum_toFinset _ (List.nodup_finRange _),ha]
  unfold Lab.charge
  simp only [← Finset.mul_sum,sum_add_distrib,← sum_filter,hb,
    Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [global,← step_exact z.T hn]
  have hh : (M.toFinset.card:ℝ) ≤ r := by exact_mod_cast h
  unfold dt
  linarith only [mul_le_mul_of_nonneg_right hh
    (mul_nonneg (step_pos z.temp hn).le (z.rare_nn n))]

end Chrono

end Reduction

end Kondo
