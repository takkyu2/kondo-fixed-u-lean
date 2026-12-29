module

public import Kondo.PauliSlot

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Gas

variable {X I : Type} {dt T u g s q δ : ℝ} {φ : X → ℝ} {L : List X}
  {F R K : Gas.Field X → Gas.Field X → ℝ}
  {O : X → Dir → VertexPoly X} {V : Gas.Field X → VertexPoly X}

def probePair (A : SpinState X) (Z : VertexPoly X) (f : Obs X) (Y : List (Gas.Field X)) :=
  evalF Z fun k => A (attach k.1 f) (k.2++Y)

def SlotRule (A : SpinState X) (O : X → Dir → VertexPoly X) (dt g : ℝ) (φ : X → ℝ) :=
  ∀ x f Y, A (used x f) Y = φ x * A (addAt x none f) Y +
    ∑ a, dt * angle g a * probePair A (O x a) (addAt x (some a) f) Y

variable [Fintype X]

theorem unfold_pair (F R K : Gas.Field X → Gas.Field X → ℝ) (L : List X)
    (dt g u : ℝ) (φ : X → ℝ) (x : X) (a : Dir) (f : Obs X) (Y : List (Gas.Field X)) :
    unfoldWeight (tagSeed (seed L dt g u φ f) (pauliPair x a)) F R K id [] Y =
      ∑ b, sg (axis a) b * expand Sum.inl L dt g u φ (extend F R K id) f
        (Sum.inl (true,x,Gas.flip (axis a) b)::Sum.inl (false,x,b)::Y.map Sum.inr) := by
  simp only [unfoldWeight,tagSeed,pauliPair,evalF_sum,evalF_single,List.nil_append]
  apply sum_congr rfl
  intro b _
  congr 1
  rw [← attach_nil f,← seed_read]
  apply congrArg (seed L dt g u φ f [])
  funext W
  simp [readout]

theorem profile_slot (hf : ∀ i j, F j i = -F i j) (hk : ∀ i j, K j i = -K i j)
    (hL : Surface L) (ho : ∀ x a f, Observes (seed L dt g u φ f)
      (tagSeed (seed L dt g u φ f) (pauliPair x a)) F R K (O x a)) :
    SlotRule (profile L dt g u φ F R K) O dt g φ := by
  intro x f Y
  refine (expand_slot Sum.inl _ (extend_flip hf hk R id) hL dt g u φ x f
    (Y.map Sum.inr)).trans ?_
  refine congrArg (_ + ·) (sum_congr rfl ?_)
  intro a _
  have hh := ho x a (addAt x (some a) f) (T:=id) (B:=K) ⟨hk,fun _ _ => rfl⟩ [] Y
  rw [unfold_pair,← profile_at] at hh
  unfold insertions history at hh
  simp only [List.append_nil,List.map_id] at hh
  exact congrArg (dt * angle g a * ·) hh

end Reduction

end Kondo
