module

public import Kondo.ChronoOnly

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

omit [Fintype V]

structure Guide (π : X → V) (τ : X → ℝ) (Z : List X) (W : List (Gas.Field X)) : Prop where
  order : (W.map (Gas.stamp π τ)).Pairwise InOrder
  before : ∀ e ∈ W, ∀ x ∈ Z, earlier π τ e.2.1 x

theorem irreversible (π : X → V) (τ : X → ℝ) (x : X) : ¬ earlier π τ x x := by
  simp [earlier]

theorem Guide.tail (h : Guide π τ (i::Z) W) : Guide π τ Z W :=
  ⟨h.order,fun w hw x hx => h.before w hw x (List.mem_cons_of_mem _ hx)⟩

theorem Guide.push (h : Guide π τ (i::Z) W) (hz : (i::Z).Pairwise (earlier π τ))
    (hu : (U.map (Gas.stamp π τ)).Pairwise InOrder) (hi : ∀ y ∈ U, (y : Gas.Field X).2.1 = i) :
    Guide π τ Z (U++W) := by
  constructor
  · rw [List.map_append,List.pairwise_append]
    refine ⟨hu,h.order,?_⟩
    intro a ha b hb
    obtain ⟨⟨o,x,s⟩,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb
    obtain rfl : x = i := hi _ hx
    exact stamp_before _ _ (h.before _ he _ List.mem_cons_self)
  intro e he
  rcases List.mem_append.mp he with hu|hw
  · rw [hi _ hu]
    exact (List.pairwise_cons.mp hz).1
  exact h.tail.before e hw

theorem Guide.pair (h : Guide π τ (i::Z) W) (hz : (i::Z).Pairwise (earlier π τ))
    (s t : Bool) : Guide π τ Z ((true,i,s)::(false,i,t)::W) := by
  exact h.push (U:=[(true,i,s),(false,i,t)]) hz
    (by simp [InOrder,Before,Gas.stamp]) (by simp)

theorem Guide.four (h : Guide π τ (i::Z) W) (hz : (i::Z).Pairwise (earlier π τ)) :
    Guide π τ Z (quartet i ++ W) := by
  have h0 : Ordered π τ [i] [] := by constructor <;> simp
  have he := (ordered_four h0 (by simp)).order
  exact h.push hz (by simpa using he) (by simp [quartet])

end Chrono

end Reduction

end Kondo
