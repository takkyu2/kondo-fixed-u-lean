module

public import Kondo.OmitMark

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

def reserve (B : Op V) (T u : ℝ) := Real.exp ((1/T) * budget (offset B u))

theorem kick_cap (B : Op V) (u : ℝ) (hd : 0 ≤ dt) :
    Cap (kick B u dt) (Real.exp (dt*budget (offset B u))) := by
  refine (Gaps.cap_identity.sub ((cap_budget (offset B u)).scale dt)).mono ?_
  rw [abs_of_nonneg hd,add_comm]
  exact Real.add_one_le_exp _

theorem back_const {I : Type} {D : I → Op V} {Z : List I}
    (h : ∀ i ∈ Z, Cap (D i) a) :
    Cap (backwards D Z) (a^Z.length) := by
  induction Z with
  | nil => rw [List.length_nil,pow_zero]; exact Gaps.cap_identity
  | cons i Z ih =>
    rw [backwards_cons,List.length_cons,pow_succ]
    exact (ih fun j hj => h j (List.mem_cons_of_mem _ hj)).mul (h _ (by simp))

end Chrono

end Reduction

end Kondo
