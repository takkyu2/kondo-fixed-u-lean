module

public import Kondo.TempoCov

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

variable {X : Type} {l : List (Token X)} {c d : Gas.Config X Mark} {x : X}

omit [Fintype V]

def impose (l : List (Token X)) (c : Gas.Config X Mark) :=
  l.foldl (fun (b : Gas.Config X Mark) p => Function.update b p.1 (some (some p.2))) c

theorem imposed (h : (l.map Prod.fst).Nodup)
    (hc : ∀ x ∈ l.map Prod.fst, c x = none) (f : Obs X) :
    attach l f c = f (impose l c) := by
  induction l generalizing c with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨hp,hl⟩ := List.nodup_cons.mp h
    rw [attach_cons,addAt_apply,ite_eq_left (hc _ List.mem_cons_self)]
    apply ih hl
    intro x hx
    rw [Function.update_of_ne (show x ≠ p.1 from fun h => hp (h ▸ hx)),
      hc _ (List.mem_cons_of_mem _ hx)]

theorem impose_out (c : Gas.Config X Mark) (hx : x ∉ l.map Prod.fst) :
    impose l c x = c x := by
  induction l generalizing c with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at hx
    exact (ih _ hx.2).trans (Function.update_of_ne hx.1 _ _)

theorem impose_eq (l : List (Token X)) (h : c x = d x) : impose l c x = impose l d x := by
  induction l generalizing c d with
  | nil => exact h
  | cons p l ih =>
    rw [impose,impose,List.foldl_cons,List.foldl_cons]
    apply ih
    by_cases hx : x = p.1
    · simp [hx]
    simp [Function.update_of_ne hx,h]

end Chrono

end Reduction

end Kondo
