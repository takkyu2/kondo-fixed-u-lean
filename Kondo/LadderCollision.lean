module

public import Kondo.LadderMass

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {I M D : Type} {d : I → I → ℝ} {f g : I → ℝ} {w v : List M → ℝ}
  {a b c h p q r s t u : ℝ} {m : List M} {i j : I}
  {C U : I → I → ℝ} {V P Q : I → Poly I M} {dt : ℝ}
  {A B H : Matrix I I ℝ} {W Z R : I → Wire I M}
variable {ψ : M → M → ℝ} {l : ℝ}

def hits (f : M → ℝ) (m : List M) := (m.map f).sum

theorem hits_nn {f : M → ℝ} (hf : ∀ x, 0 ≤ f x) (m : List M) : 0 ≤ hits f m := by
  induction m with
  | nil => simp [hits]
  | cons x m ih => exact add_nonneg (hf x) ih

theorem hits_le {f : M → ℝ} (hf : ∀ x, f x ≤ 1) (m : List M) :
    hits f m ≤ m.length := by
  induction m with
  | nil => simp [hits]
  | cons x m ih =>
    simpa [hits,add_comm] using add_le_add (hf x) ih

theorem hits_append (f : M → ℝ) (m n : List M) :
    hits f (m++n) = hits f m + hits f n := by simp [hits]

def collision (ψ : M → M → ℝ) (m : List M) :=
  match m.reverse with
  | [] => (0:ℝ)
  | x::r => hits (ψ x) r

def acrossCost (ψ : M → M → ℝ) (m n : List M) :=
  match m.reverse with
  | [] => (0:ℝ)
  | x::_ => hits (ψ x) n

structure ChargeMap (ψ : M → M → ℝ) : Prop where
  nn : ∀ x y, 0 ≤ ψ x y
  one : ∀ x y, ψ x y ≤ 1

theorem ChargeMap.pos (h : ChargeMap ψ) (m : List M) : 0 ≤ collision ψ m := by
  rw [collision]
  split
  · exact le_rfl
  next => exact hits_nn (h.nn _) _

theorem ChargeMap.cap (h : ChargeMap ψ) (m : List M) : collision ψ m ≤ m.length := by
  rw [collision,← List.length_reverse (as:=m)]
  cases m.reverse
  · simp
  next => exact (hits_le (h.one _) _).trans (by simp)

theorem collision_short (h : m.length ≤ 1) (ψ : M → M → ℝ) : collision ψ m = 0 := by
  rcases m with _|⟨a,_|⟨b,l⟩⟩
  · rfl
  · simp [collision,hits]
  simp at h

theorem ChargeMap.cross (h : ChargeMap ψ) (m n : List M) : 0 ≤ acrossCost ψ m n := by
  rw [acrossCost]
  split
  · exact le_rfl
  next x => exact hits_nn (h.nn _) _

theorem ChargeMap.join (h : ChargeMap ψ) (m n : List M) :
    collision ψ (n++m) ≤ collision ψ m + collision ψ n + acrossCost ψ m n := by
  unfold collision acrossCost
  rw [List.reverse_append]
  cases m.reverse with
  | nil => simp
  | cons x r =>
    simp only [List.cons_append,hits_append]
    have he : hits (ψ x) n.reverse = hits (ψ x) n := by
      simp [hits,List.map_reverse]
    have hn := h.pos n
    unfold collision at hn
    rw [he]
    exact add_le_add_left (le_add_of_nonneg_right hn) _

end Reduction

end Kondo
