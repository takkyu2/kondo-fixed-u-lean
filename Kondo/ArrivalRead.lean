module

public import Kondo.ArrivalMarks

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

variable {X V : Type} {π : X → V} {q s r g u dt T h b d e a M β : ℝ}
  {Z : VertexPoly X} {O : X → Dir → VertexPoly X} {z : Dir} {l : List (Token X)}
  {i j : V} {t : V → ℝ} {x : X} {c : Rates X V}

variable [Fintype X] {σ : Spins π} {S R B : Finset V} {f F : Obs X} {α p : Gas.Tag}
  {W : List (Gas.Field X)} {A : Bool → SpinState X} {ξ : Bool → X → ℝ} {y : Bool}
  {P : Finset V → Obs X → Gas.Tag → ℝ → Prop}

def readSpin (Λ : (List (Gas.Field X) → ℝ) →ₗ[ℝ] ℝ) (A : SpinState X) : SpinState X where
  toFun f W := Λ fun Y => A f (W++Y)
  map_add' f g := by
    funext W
    rw [Pi.add_apply,← map_add]
    apply congrArg Λ
    funext Y
    simp
  map_smul' a f := by
    funext W
    rw [Pi.smul_apply,RingHom.id_apply,← map_smul]
    apply congrArg Λ
    funext Y
    simp

omit [Fintype X] in
theorem readSpin_at (Λ : (List (Gas.Field X) → ℝ) →ₗ[ℝ] ℝ) (A : SpinState X)
    (f : Obs X) (W : List (Gas.Field X)) :
    readSpin Λ A f W = Λ (fun Y => A f (W++Y)) := rfl

theorem SpinResponse.read (H : SpinResponse π A O dt g b ξ) (Λ : (List (Gas.Field X) → ℝ) →ₗ[ℝ] ℝ) :
    SpinResponse π (fun y => readSpin Λ (A y)) O dt g b ξ := by
  refine ⟨?_,H.field,?_⟩
  · intro y f L U R
    rw [readSpin_at,readSpin_at,← smul_eq_mul,← map_smul]
    apply congrArg Λ
    funext Y
    rw [Pi.smul_apply,List.append_assoc (L++U),List.append_assoc (U++L),H.skew y f,smul_eq_mul]
  intro y x f W
  have he : (fun Y => A y (used x f) (W++Y)) =
      ξ y x • (fun Y => A true (addAt x none f) (W++Y)) +
      ∑ a, (dt * angle g a) • (fun Y =>
        probePair (A y) (O x a) (addAt x (some a) f) (W++Y)) := by
    funext Y
    simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,H.occupied]
  rw [readSpin_at,he]
  simp only [map_add,map_smul,map_sum,smul_eq_mul,probePair,map_evalF,readSpin_at,
    List.append_assoc]

end Reduction

end Kondo
