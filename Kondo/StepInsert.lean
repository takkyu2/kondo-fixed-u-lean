module

public import Kondo.StepTime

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

variable {I : Type}

theorem push_trace {X : Op V} {F : I → Op V} {Y : List I} (h : Y.Nodup)
    (hy : Y ≠ []) (hs : Cap S 1) {c : I → ℝ} (hf : ∀ i, Cap (F i) (c i)) :
    ∃ D : I → Op V, (∀ i, Cap (D i) (c i)) ∧
      backwards (fun i => X * F i) Y * S = backwards (fun i => X * D i) Y := by
  cases Y with
  | nil => contradiction
  | cons i Y =>
    let D := fun j => if j = i then F i * S else F j
    refine ⟨D,fun j => ?_,?_⟩
    · by_cases hj : j = i
      · subst j
        simpa only [D,ite_eq_left rfl,mul_one] using (hf i).mul hs
      simpa only [D,ite_eq_right hj] using hf j
    have hh : backwards (fun j => X * D j) Y = backwards (fun j => X * F j) Y := by
      apply congrArg List.prod
      apply List.map_congr_left
      intro j hj
      have hn : j ≠ i := fun he => (List.nodup_cons.mp h).1 (he ▸ List.mem_reverse.mp hj)
      simp only [D,ite_eq_right hn]
    rw [backwards_cons,backwards_cons,hh]
    simp only [D,ite_eq_left rfl,mul_assoc]

end Chrono

end Reduction

end Kondo
