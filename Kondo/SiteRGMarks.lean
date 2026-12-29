module

public import Kondo.PortUpdate
public import Kondo.QuartSlot

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Gas Kondo.Gas.Hub

variable {X L I M : Type} {dt u g : ℝ} {G : List I → ℝ}
  {C : I → I → ℝ} {B : L → L → ℝ} {φ : X → ℝ} {s : List X}
  {x : X} {a b : Fork I} {T : Gas.Field X → I} {f : Obs X}

abbrev Token (X : Type) := X × Dir

def attach (l : List (Token X)) (f : Obs X) : Obs X :=
  l.foldr (fun p w => addAt p.1 (some p.2) w) f

@[simp] theorem attach_nil (f : Obs X) : attach [] f = f := rfl
@[simp] theorem attach_cons (l : List (Token X)) (p : Token X) (f : Obs X) :
    attach (p::l) f = addAt p.1 (some p.2) (attach l f) := rfl

theorem attach_append (l m : List (Token X)) (f : Obs X) :
    attach (l++m) f = attach l (attach m f) := by simp [attach]

theorem attach_move (l : List (Token X)) (x : X) (i : Mark) (f : Obs X) :
    attach l (addAt x i f) = addAt x i (attach l f) := by
  induction l with
  | nil => rfl
  | cons y l ih => rw [attach_cons,attach_cons,ih,Gas.commute y.1 x]

theorem attach_kill (l : List (Token X)) (x : X) (i : Dir) (f : Obs X)
    (h : x ∈ l.map Prod.fst) : addAt x (some i) (attach l f) = 0 := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    rw [List.map_cons,List.mem_cons] at h
    rw [attach_cons]
    rcases h with rfl|h
    · simp
    rw [Gas.commute,ih h,map_zero]

theorem attach_nodup (l : List (Token X)) (h : attach l f ≠ 0) :
    (l.map Prod.fst).Nodup := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [attach_cons] at h
    rw [List.map_cons,List.nodup_cons]
    exact ⟨fun hm => h (attach_kill _ _ _ _ hm),ih fun hz => h (by rw [hz,map_zero])⟩

theorem attach_length [Fintype X] (l : List (Token X)) (h : attach l f ≠ 0) :
    l.length ≤ Fintype.card (Token X) := by
  have ht := (attach_nodup l h).length_le_card
  simp [Token,Dir] at ht ⊢
  omega

end Reduction

end Kondo
