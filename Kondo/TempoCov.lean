module

public import Kondo.TempoBridge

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

variable {X : Type} {F : X → X → ℝ} {Z L₀ : List X} {W : List (Gas.Field X)}

omit [Fintype V]

theorem clear_holes (F : X → X → ℝ) (f : Obs X) (g u dt : ℝ)
    (hz : ∀ x ∈ L₀, x ∉ Z) (hw : ∀ x s, (true,x,s) ∉ W ∨ (false,x,s) ∉ W) :
    expand id Z dt g u 0 (markedCov F (L₀++Z)) f W =
      expand id Z dt g u 0 (markedCov F Z) f W := by
  induction L₀ with
  | nil => rfl
  | cons i A ih =>
    have hi := hz i List.mem_cons_self
    rw [List.cons_append,show markedCov F (i::(A++Z)) = Tied.both i (markedCov F (A++Z))
      from rfl,Tied.both,expand_avoid hi (hw _ _),expand_avoid hi (hw _ _)]
    exact ih (fun x hx => hz x (List.mem_cons_of_mem _ hx))

theorem restore_cov (F : X → X → ℝ) (f : Obs X) (g u dt : ℝ)
    (hs : Surface L₀) (hz : Z.Nodup) (hw : ∀ x s, (true,x,s) ∉ W ∨ (false,x,s) ∉ W) :
    expand id Z dt g u 0 (markedCov F L₀) f W =
      expand id Z dt g u 0 (markedCov F Z) f W := by
  let A := L₀.filter (fun x => decide (x ∉ Z))
  have hd : ∀ x ∈ A, x ∉ Z := by simp [A]
  have hh : (A++Z).Nodup := List.nodup_append.mpr ⟨hs.1.filter _,hz,fun {x} hx _ hy e => hd x hx (e ▸ hy)⟩
  have hc : markedCov F L₀ = markedCov F (A++Z) := by
    rw [marked_eq F hs.1,marked_eq F hh]
    have hx (x : X) : x ∈ A++Z := by simp [A,hs.2];tauto
    simp only [hx,hs.2]
  rw [hc,clear_holes F f g u dt hd hw]

theorem scheduled_unique (R : Script V n) :
    ∀ (x : Slot V n) s, (true,x,s) ∉ scheduled R ∨ (false,x,s) ∉ scheduled R := by
  rintro ⟨k,i⟩ s
  have he (p : Bool) (h : (p,(k,i),s) ∈ scheduled R) : R k = some (p,i,s) := by
    obtain ⟨j,hj,ha⟩ := List.mem_filterMap.mp h
    cases hb : R j with
    | none => simp [hb] at ha
    | some v =>
      obtain ⟨q,x,t⟩ := v
      simp [hb,whenAt] at ha
      obtain ⟨rfl,⟨rfl,rfl⟩,rfl⟩ := ha
      exact hb
  by_contra! h
  have hc := (he _ h.1).symm.trans (he _ h.2)
  simp at hc

end Chrono

end Reduction

end Kondo
