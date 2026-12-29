module

public import Kondo.ChronoGuide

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

open Kondo.Gas Kondo.Gas.Hub Kondo.Reduction.Tied

variable {V X : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {A B D S Y : Op V} {T g u dt : ℝ} {η : V → ℝ}
  {π : X → V} {τ : X → ℝ} {F : X → X → ℝ} {i : X}
  {W U : List (Gas.Field X)} {Z : List X} {f : Obs X}

/-- Ordered events on the time circle. Only a bulk event is an interaction slot. -/
abbrev Event (X V : Type) := X ⊕ (Op V ⊕ Gas.Field X)

@[match_pattern] abbrev Event.bulk (x : X) : Event X V := Sum.inl x
@[match_pattern] abbrev Event.spin (D : Op V) : Event X V := Sum.inr (Sum.inl D)
@[match_pattern] abbrev Event.leg (e : Gas.Field X) : Event X V := Sum.inr (Sum.inr e)

open Event

variable {l : List (Event X V)}

def slotsOf (l : List (Event X V)) := l.filterMap (fun p =>
  match p with | bulk x => some x | _ => none)

def places (l : List (Event X V)) := l.filterMap (fun p =>
  match p with | bulk x => some x | leg e => some e.2.1 | _ => none)

def inputs (l : List (Event X V)) := (l.filterMap (fun p =>
  match p with | leg e => some e | _ => none)).reverse

def admissible : Event X V → Prop
  | spin S => Only S
  | _ => True

def particle (π : X → V) (b : Gas.Config X Mark) (x : X) :=
  match b x with
  | none => (1:Op V)
  | some m => atSite (π x) (pauli (spinTag m))

def update (π : X → V) (b : Gas.Config X Mark) : Event X V → Op V
  | spin S => S
  | leg _ => 1
  | bulk i => particle π b i

def observe (ω : Op V →ₗ[ℝ] ℝ) (π : X → V) (l : List (Event X V)) (S : Op V) : Obs X :=
  fun b => ω (backwards (update π b) l * S)

def action (o : V → ℕ) (J : V → V → ℝ) (π : X → V) (τ : X → ℝ) (dt g u : ℝ) :
    Event X V → Op V
  | spin S => S
  | leg e => timed o J (Gas.stamp π τ e)
  | bulk x => tiedFactor o J π τ (exchangeAmp X g dt) 0 (dt*u) x

omit [Fintype V] in
theorem membership (l : List (Event X V)) :
    (∀ x ∈ slotsOf l, x ∈ places l) ∧ (∀ e ∈ inputs l, e.2.1 ∈ places l) := by
  induction l with
  | nil => simp [slotsOf,inputs]
  | cons p l ih =>
    rcases p with i|D|e <;>
      simp only [slotsOf,places,inputs,List.filterMap_cons,List.mem_reverse,List.mem_cons] at * <;>
      grind

end Chrono

end Reduction

end Kondo
