module

public import Kondo.OmitFree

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

def budget (A : Op V) := size (fun i => size (A i))

theorem cap_budget (A : Op V) : Cap A (budget A) := by
  refine ⟨nonneg _,fun x => ?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg (nonneg _) (nonneg _))
  rw [mul_pow,size_sq,size_sq (fun i => size (A i)),Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (dot_le (A i) x) _

theorem back_cap {I : Type} {D : I → Op V} {c : I → ℝ} {Z : List I}
    (h : ∀ i ∈ Z, Cap (D i) (c i)) :
    Cap (backwards D Z) (Z.map c).prod := by
  induction Z with
  | nil => exact Gaps.cap_identity
  | cons i Z ih =>
    rw [backwards_cons,List.map_cons,List.prod_cons,mul_comm (c i)]
    exact (ih fun j hj => h j (List.mem_cons_of_mem _ hj)).mul (h _ (by simp))

end Chrono

end Reduction

end Kondo
