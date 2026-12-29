module

public import Kondo.ArrivalTouched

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

/-- The two entries are a normalized state and its normalized finite difference.
The field budget is summed over time at each site, so a single time
slice can carry the entire field. -/
structure SpinResponse (π : X → V) (A : Bool → SpinState X) (O : X → Dir → VertexPoly X)
    (dt g b : ℝ) (ξ : Bool → X → ℝ) : Prop where
  skew : ∀ y, SkewState (A y)
  field : ∀ y i, (∑ x ∈ slots π i, |ξ y x|) ≤ ∑ _x ∈ slots π i, dt*b
  occupied : ∀ y x f W, A y (used x f) W =
    ξ y x * A true (addAt x none f) W +
    ∑ a, dt * angle g a * probePair (A y) (O x a) (addAt x (some a) f) W

def Majorant (A : Bool → SpinState X) (σ : Spins π) (r e M : ℝ) :=
  ∀ y {S f W}, Gas.Good σ S f → (-1:ℝ)^W.length = e →
    |A y f W| ≤ M*r^W.length * vol S

def ChargedBound (A : Bool → SpinState X) (σ : Spins π) (c : Rates X V) (r e M : ℝ) :=
  ∀ y {R B f W α}, Disjoint R B → Gas.Good σ (R ∪ B) f → α ≠ 0 → Charged π R α f →
    (-1:ℝ)^W.length = e → |A y f W| ≤ M*r^W.length * vol (R ∪ B) * price c B R

def AtBlank (A : Bool → SpinState X) (σ : Spins π) (r e : ℝ) :=
  ∀ y {f W}, Gas.Good σ ∅ f → (-1:ℝ)^W.length = e → |A y f W| ≤ r^W.length

theorem at_blank (hf : Gas.Good σ ∅ F) (h0 : F (blank X Mark) = 1)
    (h : ∀ y W, (-1:ℝ)^W.length = e → |A y F W| ≤ r^W.length) : AtBlank A σ r e := by
  intro y f W hg hw
  rw [empty_uniq hg hf h0,map_smul,Pi.smul_apply,smul_eq_mul,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hg.norm _)).trans (h y W hw)

theorem even_length {n : ℕ} (hn : n%2 = 0) : (-1:ℝ)^n = 1 := by
  rw [show n = 2*(n/2) by omega,pow_mul]
  norm_num

end Reduction

end Kondo
